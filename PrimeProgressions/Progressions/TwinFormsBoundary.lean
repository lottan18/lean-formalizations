import Progressions.TwinForms

/-! # Generalized twins, from [1,N] to cyclic bases
Estimate the cost of wrapping the scalar base at the two endpoints.
The Selberg square is bounded crudely by truncating at R. -/
noncomputable section
open Finset Real PrimeLattice.IndependentBases PrimeLattice.TerminalBoxes
  PrimeLattice.BoxDuals
namespace Progressions.Twins.TwinForms
variable {T U : Type*} [Fintype T] {N : ℕ} [NeZero N]
  {W B : ℕ} {H : Finset ℕ} {χ : ℝ → ℝ} {R η γ K : ℝ} {b : Vec 1}

theorem truncation (hχ : Cutoff χ) (hK : ∀ x, |χ x| ≤ K) (hR : 1 < R)
    (n : ℕ) : |mollified χ R n| ≤ R * K := by
  have hK' : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  let S := n.divisors.filter (fun m : ℕ => (m:ℝ) ≤ R)
  have hs : (S.card:ℝ) ≤ R := by
    apply (Nat.cast_le.mpr (show S.card ≤ ⌊R⌋₊ from ?_)).trans (Nat.floor_le (by linarith))
    have hh : S ⊆ Icc 1 ⌊R⌋₊ := by
      intro m hm
      obtain ⟨hd,hl⟩ := mem_filter.mp hm
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_floor hl⟩
    simpa [Nat.card_Icc] using card_le_card hh
  have he : mollified χ R n =
      ∑ m ∈ S, (ArithmeticFunction.moebius m:ℝ)*χ (log m / log R) := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro m hm hm'
    have hl : R < m := lt_of_not_ge fun h => hm' (mem_filter.mpr ⟨hm,h⟩)
    rw [hχ.support _ ((lt_div_iff₀ (log_pos hR)).mpr
      (by rw [one_mul]; exact log_lt_log (zero_lt_one.trans hR) hl)),mul_zero]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => K) ?_).trans ?_)
  · intro m _
    rw [abs_mul]
    have hμ : |(ArithmeticFunction.moebius m:ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m))
    exact (mul_le_mul hμ (hK _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs hK'

def cap (W : ℕ) (R K : ℝ) := |scale W R| * (R*K)^2

theorem product_bound (hχ : Cutoff χ) (hK : ∀ x, |χ x| ≤ K) (hR : 1 < R)
    (n : U → ℕ → ℕ) (S : Finset U) :
    |∏ v ∈ S, ∏ h ∈ H, localWeight χ W R (n v h)| ≤
      cap W R K ^ (H.card*S.card) := by
  rw [abs_prod,pow_mul,← prod_const (s:=S)]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro v _
  rw [abs_prod,← prod_const (s:=H)]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro h _
  rw [localWeight,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (truncation hχ hK hR _) _)
    (abs_nonneg _)

theorem interval_error (f g : ZMod N → ℝ) (B : ℕ) (hK : 0 ≤ K)
    (hf : ∀ x, |f x| ≤ K) (hg : ∀ x, |g x| ≤ K)
    (he : ∀ x, B ≤ x.val → x.val + B < N → f x = g x) :
    |average f - average g| ≤ 4*B*K/N := by
  let D := univ.filter (fun x : ZMod N => x.val < B ∨ N ≤ x.val + B)
  have hd : D.card ≤ 2*B := by
    have h₀ : D.card ≤ (range B ∪ Ico (N-B) N).card := by
      apply card_le_card_of_injOn ZMod.val
      · intro x hx
        have hh := (mem_filter.mp hx).2
        have ht := ZMod.val_lt x
        simp only [SetLike.mem_coe,mem_union,mem_range,mem_Ico]
        omega
      · intro x _ y _ h
        simpa only [ZMod.natCast_zmod_val] using congrArg (fun a : ℕ => (a:ZMod N)) h
    refine h₀.trans ((card_union_le _ _).trans ?_)
    rw [card_range,Nat.card_Ico]
    omega
  have hs : ∑ x, (f x-g x) = ∑ x ∈ D, (f x-g x) := by
    refine (sum_subset (subset_univ D) ?_).symm
    intro x hx hx'
    have hh : ¬(x.val < B ∨ N ≤ x.val+B) := fun h => hx' (mem_filter.mpr ⟨hx,h⟩)
    rw [he x (by omega) (by omega),sub_self]
  rw [average,average,← sub_div,← sum_sub_distrib,hs,abs_div,ZMod.card,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => K+K)
    (fun x _ => (abs_sub _ _).trans (add_le_add (hf x) (hg x)))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hh : (D.card:ℝ) ≤ 2*B := by exact_mod_cast hd
  nlinarith

end Progressions.Twins.TwinForms

/-! # Twin Proposition 5.1 with integer shifts at a finite scale -/
open Finset PrimeLattice.IndependentBases PrimeLattice.TerminalBoxes PrimeLattice.BoxDuals
namespace Progressions.Twins.TwinForms
variable {T U : Type*} [Fintype T] {N : ℕ} [NeZero N]
  {W B : ℕ} {H : Finset ℕ} {χ : ℝ → ℝ} {η γ K : ℝ} {b : Vec 1}

/-- Scalar interval correlation over bases x.val+1, hence precisely over [1,N].
For an allowed class and W>1 every signed argument is nonzero. -/
def intervalAt (N : ℕ) [NeZero N] (r : T → U → ℤ) (H : Finset ℕ) (χ : ℝ → ℝ)
    (W : ℕ) (η : ℝ) (b : Vec 1) (S : Finset U) (t : T) : ℝ :=
  average fun x : ZMod N => ∏ v ∈ S, ∏ h ∈ H,
    localWeight χ W ((N:ℝ)^η) ((W:ℤ)*(x.val+1+r t v) + b 0 + h).natAbs

theorem signed_ne_zero (hb : b ∈ residues 1 H W) (hw : 1 < W) {h : ℕ} (hh : h ∈ H)
    (x : ℤ) : (W:ℤ)*x + b 0 + h ≠ 0 := by
  intro hz
  have hd : W ∣ b 0+h := Int.natCast_dvd_natCast.mp ⟨-x,by push_cast; linarith⟩
  have hc := (shifted_coprime hb hh).symm
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_eq_left hd] at hc
  omega

theorem unwrap_shift (x : ZMod N) (r : ℤ) (hr : |r| < (B:ℤ))
    (hlo : B ≤ x.val) (hhi : x.val+B < N) :
    ((1 + x + (r:ZMod N)).val:ℤ) = x.val+1+r := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hr
  have e := ZMod.val_intCast (n:=N) ((x.val:ℤ)+1+r)
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.cast_add,Int.cast_add,
    Int.cast_natCast,Int.cast_one,ZMod.natCast_zmod_val,add_comm x 1] at e
  exact e

omit [Fintype T] in
theorem comparison (a : T → U → Box 1 N) (r : T → U → ℤ) (t : T)
    (ha : ∀ v, a t v 0 = (r t v : ZMod N)) (hr : ∀ v, |r t v| < (B:ℤ))
    (hχ : Cutoff χ) (hK : ∀ x, |χ x| ≤ K) (hR : 1 < (N:ℝ)^η) (S : Finset U) :
    |scalarAt a H χ W η b S t - intervalAt N r H χ W η b S t| ≤
      4*B*cap W ((N:ℝ)^η) K ^ (H.card*S.card) / N := by
  rw [scalarAt,intervalAt,← average_add_left (1:ZMod N)]
  refine interval_error _ _ B (by unfold cap; positivity)
    (fun x => product_bound hχ hK hR (fun v h => W*(1+x+a t v 0).val+b 0+h) S)
    (fun x => product_bound hχ hK hR
      (fun v h => ((W:ℤ)*(x.val+1+r t v)+b 0+h).natAbs) S) ?_
  intro x hlo hhi
  refine prod_congr rfl fun v _ => prod_congr rfl fun h _ => ?_
  rw [ha v,← unwrap_shift x _ (hr v) hlo hhi,← Int.natCast_mul,
    ← Int.natCast_add,← Int.natCast_add,Int.natAbs_natCast]

theorem uniform_of_interval [Nonempty T] (a : T → U → Box 1 N) (r : T → U → ℤ)
    (ha : ∀ t v, a t v 0 = (r t v : ZMod N)) (hr : ∀ t v, |r t v| < (B:ℤ))
    (hχ : Cutoff χ) (hK : ∀ x, |χ x| ≤ K) (hR : 1 < (N:ℝ)^η)
    (err : Finset U → T → ℝ)
    (hcor : ∀ S t, |intervalAt N r H χ W η b S t - 1| ≤ err S t)
    (hav : ∀ S, 4*B*cap W ((N:ℝ)^η) K ^ (H.card*S.card) / N + average (err S) ≤ γ) :
    Forms.Uniform a (majorant H χ W η b) γ := by
  let C (S : Finset U) := 4*B*cap W ((N:ℝ)^η) K ^ (H.card*S.card) / N
  refine uniform_of_correlation a (fun S t => C S + err S t) ?_ ?_
  · intro S t
    exact (abs_sub_le _ _ _).trans
      (add_le_add (comparison a r t (ha t) (hr t) hχ hK hR S) (hcor S t))
  · intro S
    have he : average (fun t => C S + err S t) =
        average (fun _ : T => C S) + average (err S) := by
      simp only [average,sum_add_distrib,add_div]
    rw [he,average_const]
    exact hav S

omit [NeZero N] in
/-- The interval error goes to zero at the truncation range of Proposition 5.1.
K bounds the smooth cutoff. B bounds the displacements. -/
theorem budget {R : ℝ} (W B m k : ℕ) (hW : 0 < W) (hR : 1 < R) (hK : 1 ≤ K)
    (hm : m ≤ k) (hN : R^(4*k+1) ≤ N) :
    4*B*cap W R K ^ m / N ≤ 4*B*K^(2*k)/R := by
  have hw' : (0:ℝ) < W := by exact_mod_cast hW
  have hr' := zero_lt_one.trans hR
  have hs : |scale W R| ≤ R := by
    rw [abs_of_pos (scale_pos hW hR),scale,div_le_iff₀ hw',mul_comm R]
    exact mul_le_mul (by exact_mod_cast Nat.totient_le W) (Real.log_le_self hr'.le)
      (Real.log_pos hR).le hw'.le
  have hc : cap W R K ≤ R^3 * K^2 := by
    unfold cap
    exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq (by ring)
  have hk' := zero_lt_one.trans_le hK
  have ha : cap W R K ^ m ≤ R^(4*k) * K^(2*k) := by
    apply (pow_le_pow_left₀ (by unfold cap; positivity) hc m).trans
    rw [mul_pow,← pow_mul,← pow_mul]
    exact mul_le_mul (pow_le_pow_right₀ hR.le (by omega))
      (pow_le_pow_right₀ hK (by omega)) (by positivity) (by positivity)
  have hN' : (0:ℝ) < N := lt_of_lt_of_le (by positivity : 0 < R^(4*k+1)) hN
  rw [div_le_div_iff₀ hN' hr']
  calc
    _ ≤ 4*B*(R^(4*k)*K^(2*k))*R := by gcongr
    _ = 4*B*K^(2*k)*R^(4*k+1) := by ring
    _ ≤ _ := by gcongr

/-- The scalar polynomial forms input of §6, expressed over [1,N],
is enough for the cyclic forms at all subsets of the vertex list. -/
theorem uniform_of_interval_forms [Fintype U] [Nonempty T]
    (a : T → U → Box 1 N) (r : T → U → ℤ)
    (ha : ∀ t v, a t v 0 = (r t v : ZMod N)) (hr : ∀ t v, |r t v| < (B:ℤ))
    (hχ : Cutoff χ) (hK : ∀ x, |χ x| ≤ K) (h₁ : 1 ≤ K)
    (hw : 0 < W) (hR : 1 < (N:ℝ)^η)
    (hn : ((N:ℝ)^η)^(4*(H.card*Fintype.card U)+1) ≤ N)
    {ε : ℝ} (hforms : ∀ S, |average (intervalAt N r H χ W η b S) - 1| ≤ ε)
    (herr : 4*B*K^(2*(H.card*Fintype.card U))/(N:ℝ)^η + ε ≤ γ) :
    Forms.Uniform a (majorant H χ W η b) γ := by
  rw [uniform_iff]
  intro S
  refine (abs_sub_le _ (average (intervalAt N r H χ W η b S)) _).trans
    ((add_le_add ?_ (hforms S)).trans herr)
  have he : scalar a H χ W η b S - average (intervalAt N r H χ W η b S) =
      average (fun t => scalarAt a H χ W η b S t - intervalAt N r H χ W η b S t) := by
    simp only [scalar,average,sum_sub_distrib,sub_div]
  rw [he]
  have hb := budget W B (H.card*S.card) (H.card*Fintype.card U) hw hR h₁
    (Nat.mul_le_mul_left _ (card_le_univ S)) hn
  exact (abs_average_le_average_abs _).trans ((average_mono (fun t =>
    (comparison a r t (ha t) (hr t) hχ hK hR S).trans hb)).trans_eq (average_const _))

end Progressions.Twins.TwinForms

