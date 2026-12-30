import GroupIntersective.Rice

/-! # The derivative on a residue class

For a polynomial with f' = p^t g and g nonzero modulo p, pass to the
class x + pℤ. Removing the new common power of p from g(x+pX)
leaves degree modulo p at most the multiplicity of x in g mod p.
Thus the sum of the degrees needed in the next step of the
complete-sum estimate is bounded by the present degree. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace GroupIntersective.Rice
variable {p t n k : ℕ} {f g : ℤ[X]}

abbrev red (p : ℕ) (g : ℤ[X]) := g.map (Int.castRingHom (ZMod p))

def branch (f : ℤ[X]) (p : ℕ) (x : ℤ) := (taylor x f).comp (C (p:ℤ) * X)

theorem branch_eval (f : ℤ[X]) (p : ℕ) (x y : ℤ) :
    (branch f p x).eval y = f.eval (x + (p:ℤ)*y) := by
  rw [branch,eval_comp,eval_mul,eval_C,eval_X,taylor_eval,add_comm]

theorem branch_degree (f : ℤ[X]) (hp : p.Prime) (x : ℤ) :
    (branch f p x).natDegree = f.natDegree := by
  rw [branch,natDegree_comp,natDegree_taylor,natDegree_C_mul (by exact_mod_cast hp.ne_zero),
    natDegree_X,mul_one]

theorem red_zero (p : ℕ) (f : ℤ[X]) : red p f = 0 ↔ C (p:ℤ) ∣ f := by
  rw [C_dvd_iff_dvd_coeff,Polynomial.ext_iff]
  simp only [red,coeff_map,Int.coe_castRingHom,coeff_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem extract_power (hn : ¬ C ((p:ℤ)^n) ∣ f) :
    ∃ (t : ℕ) (g : ℤ[X]), t < n ∧ f = C ((p:ℤ)^t) * g ∧ red p g ≠ 0 := by
  induction n generalizing f with
  | zero => simp at hn
  | succ n ih =>
    by_cases hr : red p f = 0
    · obtain ⟨u,rfl⟩ := (red_zero _ _).mp hr
      have hu : ¬ C ((p:ℤ)^n) ∣ u := by
        intro hv
        apply hn
        rw [pow_succ',map_mul]
        exact mul_dvd_mul_left _ hv
      obtain ⟨t,g,ht,rfl,hg⟩ := ih hu
      exact ⟨t+1,g,Nat.succ_lt_succ ht,by rw [pow_succ',map_mul,mul_assoc],hg⟩
    · exact ⟨0,f,by omega,by simp,hr⟩

theorem initial_derivative (hd : 2 ≤ f.natDegree) (hp : p.Prime) :
    ∃ (t : ℕ) (g : ℤ[X]), t < gamma f p ∧ derivative f = C ((p:ℤ)^t) * g ∧ red p g ≠ 0 := by
  apply extract_power
  rintro ⟨g,hg⟩
  apply gamma_spec hd hp
  intro n
  rw [hg,eval_mul,eval_C,Nat.cast_pow]
  exact dvd_mul_right _ _

theorem branch_power (hp : p.Prime) (hg : red p g ≠ 0) (x : ℤ) :
    let r := rootMultiplicity (x : ZMod p) (red p g)
    ∃ (v : ℕ) (u : ℤ[X]), v ≤ r ∧ branch g p x = C ((p:ℤ)^v) * u ∧
      red p u ≠ 0 ∧ (red p u).natDegree ≤ v := by
  let : Fact p.Prime := ⟨hp⟩
  intro r
  have hn : ¬ (p:ℤ) ∣ (taylor x g).coeff r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (Int.castRingHom (ZMod p)) _ ≠ 0
    rw [← coeff_map,map_taylor,Int.coe_castRingHom]
    unfold r
    rw [rootMultiplicity_eq_natTrailingDegree,← taylor_apply]
    exact trailingCoeff_nonzero_iff_nonzero.mpr (mt (taylor_eq_zero _ _).mp hg)
  have hu : ¬ C ((p:ℤ)^(r+1)) ∣ branch g p x := by
    intro h
    have ht := (C_dvd_iff_dvd_coeff _ _).mp h r
    rw [branch,comp_C_mul_X_coeff,pow_succ'] at ht
    exact hn ((mul_dvd_mul_iff_right (pow_ne_zero _ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0))).mp ht)
  obtain ⟨v,u,hv,he,hne⟩ := extract_power hu
  refine ⟨v,u,by omega,he,hne,natDegree_le_iff_coeff_eq_zero.mpr ?_⟩
  intro i hi
  rw [red,coeff_map,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := congrArg (fun F : ℤ[X] => F.coeff i) he
  simp only [branch,comp_C_mul_X_coeff,coeff_C_mul] at h
  apply (mul_dvd_mul_iff_left (pow_ne_zero v (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0))).mp
  rw [← h,← pow_succ]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _

theorem derivative_branch (h : derivative f = C ((p:ℤ)^t) * g)
    {x : ℤ} {v : ℕ} {u : ℤ[X]} (h' : branch g p x = C ((p:ℤ)^v) * u) :
    derivative (branch f p x) = C ((p:ℤ)^(t+1+v)) * u := by
  simp only [branch,taylor_apply,derivative_comp,derivative_add,derivative_mul,
    derivative_C,derivative_X,zero_mul,mul_one,zero_add,add_zero,one_mul,h,
    mul_comp,C_comp] at h' ⊢
  rw [h',pow_add,pow_succ,map_mul,map_mul]
  ring

theorem sum_multiplicities (hp : p.Prime) (g : ℤ[X]) [NeZero p] :
    ∑ x : ZMod p, rootMultiplicity x (red p g) ≤ (red p g).natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [← count_roots]
  rw [Multiset.sum_count_eq_card (fun _ _ => mem_univ _)]
  exact card_roots' _

end GroupIntersective.Rice
