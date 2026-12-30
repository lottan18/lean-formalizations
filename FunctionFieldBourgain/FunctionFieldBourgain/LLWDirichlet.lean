import FunctionFieldBourgain.Short
import FunctionFieldBourgain.Minor

/-! # Theorem 3.1 of Lê–Liu–Wooley, Dirichlet approximation

The first L coefficients of αg yield q^L conditions on q^(L+1)
possible multipliers. Polynomial division cancels common factors.
-/
noncomputable section
namespace FunctionFieldBourgain.LLWProof
open Polynomial Finset
open scoped Classical
variable {F : Type*} [Field F] [Fintype F]

theorem close_monomials {α : Torus F} {L : ℕ}
    (h : ∀ j : Fin L, α (X^j.val) = 0) : Close L α := by
  intro f hf
  by_cases hv : f = 0
  · simp [hv]
  have hd := mem_ball.mp hf
  rw [degree_eq_natDegree hv] at hd
  rw [f.as_sum_range_C_mul_X_pow' (WithBot.coe_lt_coe.mp hd),map_sum]
  exact sum_eq_zero fun i hi => by
    rw [← smul_eq_C_mul,map_smul,h ⟨i,mem_range.mp hi⟩,smul_zero]

omit [Fintype F] in
theorem degree_normalized {f : F[X]} (hf : f ≠ 0) :
    (normalize f).natDegree = f.natDegree :=
  le_antisymm (natDegree_le_of_dvd (normalize_associated f).dvd hf)
    (natDegree_le_of_dvd (normalize_associated f).symm.dvd (monic_normalize hf).ne_zero)

theorem close_normalized {α : Torus F} {L : ℕ} {f : F[X]} (hf : f ≠ 0)
    (h : Close L (multiplyFreq α f)) : Close L (multiplyFreq α (normalize f)) := by
  obtain ⟨u,hu⟩ := (normalize_associated f).symm.dvd
  have hu₀ : u ≠ 0 := by
    intro hz
    apply (monic_normalize hf).ne_zero
    simp [hu,hz]
  have hdeg := degree_normalized hf
  rw [hu,natDegree_mul hf hu₀] at hdeg
  intro x hx
  rw [multiplyFreq_apply,hu,mul_assoc]
  apply h
  by_cases hx₀ : x = 0
  · simp [hx₀]
  have hd := mem_ball.mp hx
  rw [degree_eq_natDegree hx₀] at hd
  apply mem_ball.mpr
  rw [degree_eq_natDegree (mul_ne_zero hu₀ hx₀),natDegree_mul hu₀ hx₀,
    show u.natDegree = 0 by omega,zero_add]
  exact hd

/-- Combining the low digits and the shifted digits by Euclidean division. -/
theorem close_extend {α : Torus F} {a L : ℕ} {g : F[X]} (hg : g ≠ 0)
    (h : Close a α) (hd : g.natDegree ≤ a) (hc : Close L (multiplyFreq α g)) :
    Close (L+g.natDegree) α := by
  have hn := monic_normalize hg
  have hn' := close_normalized hg hc
  intro f hf
  obtain ⟨hu,hr⟩ := div_bounds hn
    (show (normalize g).natDegree ≤ L+g.natDegree by rw [degree_normalized hg]; omega)
    (mem_ball.mp hf)
  rw [degree_normalized hg,Nat.add_sub_cancel] at hu
  rw [degree_normalized hg] at hr
  rw [← modByMonic_add_div f (normalize g),map_add,
    h _ (mem_ball.mpr (hr.trans_le (WithBot.coe_le_coe.mpr hd))),zero_add]
  exact hn' _ (mem_ball.mpr hu)

theorem dirichlet_unreduced (α : Torus F) (L : ℕ) :
    ∃ g : F[X], g.Monic ∧ g.natDegree ≤ L ∧ Close L (multiplyFreq α g) := by
  let u (f : F[X]) (j : Fin L) := α (f*X^j.val)
  have hcard : (univ : Finset (Fin L → F)).card < (ball F (L+1)).card := by
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin,card_ball]
    exact pow_lt_pow_right₀ Fintype.one_lt_card (Nat.lt_succ_self _)
  obtain ⟨f,hf,g,hg,hfg,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f:=u) (fun _ _ => mem_univ _)
  have hn := sub_ne_zero.mpr hfg
  have hd := (degree_sub_le f g).trans_lt (max_lt (mem_ball.mp hf) (mem_ball.mp hg))
  rw [degree_eq_natDegree hn] at hd
  refine ⟨normalize (f-g),monic_normalize hn,(degree_normalized hn).trans_le
    (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hd)),close_normalized hn (close_monomials ?_)⟩
  intro j
  rw [multiplyFreq_apply,sub_mul,map_sub]
  exact sub_eq_zero.mpr (congrFun he j)

theorem close_residue {h : F[X]} {α : Torus F} {L : ℕ} (hm : h.Monic)
    (ha : Close L (multiplyFreq α h)) : Close (L+h.natDegree) (α - roundFrac α h) := by
    have hh := roundFrac_killed α hm
    apply close_extend hm.ne_zero (a:=h.natDegree) _ le_rfl
    · intro x hx
      rw [multiplyFreq_apply,LinearMap.sub_apply,hh _ (dvd_mul_right _ _),sub_zero]
      exact ha x hx
    · intro x hx
      have hx' : x.degree < h.degree := by
        rw [degree_eq_natDegree hm.ne_zero]
        exact mem_ball.mp hx
      have e := (div_modByMonic_unique (f:=x) 0 x hm ⟨by simp,hx'⟩).2
      simp [roundFrac,e]

/-- Dirichlet's approximation theorem in the form used at the beginning
of the proof of Lê–Liu–Wooley Theorem 3.1. -/
theorem dirichlet (α : Torus F) (L : ℕ) :
    ∃ g : F[X], Reduced g (roundFrac α g) ∧ g.natDegree ≤ L ∧
      Close L (multiplyFreq α g) := by
  obtain ⟨h,hm,hd,ha⟩ := dirichlet_unreduced α L
  let β := roundFrac α h
  have hh := roundFrac_killed α hm
  obtain ⟨g,hg⟩ := reduce hm hh
  have he := natDegree_le_of_dvd (hg.2.2 h hh) hm.ne_zero
  have hs : Close (L+h.natDegree) (α - β) := close_residue hm ha
  have hr : roundFrac α g = β := by
    apply LinearMap.ext
    intro f
    have hrem := degree_modByMonic_lt f hg.1
    rw [degree_eq_natDegree hg.1.ne_zero] at hrem
    have heq : α (f %ₘ g) = β (f %ₘ g) :=
      sub_eq_zero.mp (hs.mono (show g.natDegree ≤ L+h.natDegree by omega) _ (mem_ball.mpr hrem))
    change α (f %ₘ g) = β f
    have ht := congrArg β (modByMonic_add_div f g)
    rw [map_add,hg.2.1 _ (dvd_mul_right _ _),add_zero] at ht
    exact heq.trans ht
  refine ⟨g,hr.symm ▸ hg,he.trans hd,?_⟩
  intro x hx
  have ht := (shift_close hg.1 hs).mono (show L ≤ L+h.natDegree-g.natDegree by omega) x hx
  rw [multiplyFreq_apply,LinearMap.sub_apply,hg.2.1 _ (dvd_mul_right _ _),sub_zero] at ht
  exact ht

end FunctionFieldBourgain.LLWProof
