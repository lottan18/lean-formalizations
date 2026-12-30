import GroupIntersective.Induction

/-! Section 4, Remark 4.4. The sign of the polynomial may be reversed,
and a single integer translate ensures all three positivity conditions. -/
noncomputable section
open Polynomial Filter
namespace GroupIntersective

def PositiveShape (f : ℤ[X]) : Prop :=
  ∀ x : ℝ, 0 < x → 0 < aeval x f ∧ 0 < aeval x f.derivative ∧
    0 < aeval x f.derivative.derivative

theorem PositiveShape.integer {f : ℤ[X]} (h : PositiveShape f) (n : ℤ) (hn : 0 < n) :
    0 < f.eval n := by
  have hp := (h (algebraMap ℤ ℝ n) (by simpa)).1
  rw [aeval_algebraMap_apply_eq_algebraMap_eval] at hp
  simpa using hp

private theorem eventual_positive {f : ℤ[X]} (h : 0 < f.leadingCoeff) :
    ∀ᶠ x : ℝ in atTop, 0 < aeval x f := by
  let p := f.map (algebraMap ℤ ℝ)
  have hp : 0 < p.leadingCoeff := by
    unfold p
    rw [leadingCoeff_map_of_injective (by exact Int.cast_injective)]
    simpa
  have ht : ∀ᶠ x : ℝ in atTop, 0 < p.eval x := by
    by_cases hz : p.natDegree = 0
    · rw [leadingCoeff,hz] at hp
      filter_upwards with x
      conv_rhs => rw [eq_C_of_natDegree_eq_zero hz,eval_C]
      exact hp
    · have hd : 0 < p.degree := by
        have ht : p ≠ 0 := fun he => by simp [he] at hz
        rw [degree_eq_natDegree ht]
        exact_mod_cast Nat.pos_of_ne_zero hz
      exact (p.tendsto_atTop_of_leadingCoeff_nonneg hd hp.le).eventually
        (eventually_gt_atTop 0)
  simpa only [p,eval_map_algebraMap] using ht

theorem shift_positive {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (ha : 0 < h.leadingCoeff) :
    ∃ g : ℤ[X], IsIntersective g ∧ g.natDegree = h.natDegree ∧ PositiveShape g ∧
      ∀ A : Set ℤ, Avoids h A → Avoids g A := by
  have hd : 0 < h.derivative.leadingCoeff := by
    rw [leadingCoeff_derivative]
    exact mul_pos ha (by exact_mod_cast (show 0 < h.natDegree by omega))
  have he : 0 < h.derivative.derivative.leadingCoeff := by
    rw [leadingCoeff_derivative,natDegree_derivative]
    exact mul_pos hd (by exact_mod_cast (show 0 < h.natDegree - 1 by omega))
  obtain ⟨X₀,hX⟩ := eventually_atTop.mp
    ((eventual_positive ha).and ((eventual_positive hd).and (eventual_positive he)))
  obtain ⟨b,hb⟩ := exists_nat_gt X₀
  refine ⟨h.comp (X+C (b:ℤ)),?_,by rw [natDegree_comp,natDegree_X_add_C,mul_one],?_,?_⟩
  · intro q hq
    obtain ⟨x,hx,hd⟩ := hi q hq
    exact ⟨x-b,by simpa [eval_comp] using hx,by simpa [eval_comp] using hd⟩
  · intro x hx
    rw [derivative_comp,derivative_X_add_C,one_mul,derivative_comp,derivative_X_add_C,one_mul]
    simpa only [aeval_comp,map_add,aeval_X,
      aeval_C, algebraMap_int_eq,Int.coe_castRingHom,Int.cast_natCast] using
        hX (x+b) (by linarith)
  · intro A hf x hx y hy n hn he
    apply hf x hx y hy (n+b) (by omega)
    simpa [eval_comp] using he

theorem remark_4_4 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree) :
    ∃ g : ℤ[X], IsIntersective g ∧ g.natDegree = h.natDegree ∧ PositiveShape g ∧
      ∀ A : Set ℤ, Avoids h A → Avoids g A := by
  rcases lt_or_ge 0 h.leadingCoeff with ha|ha
  · exact shift_positive hi hk ha
  have hn : h ≠ 0 := by rintro rfl; simp at hk
  have hneg : IsIntersective (-h) := by
    intro q hq
    obtain ⟨x,hx,hd⟩ := hi q hq
    exact ⟨x,by simpa,by simpa⟩
  have hk' : 2 ≤ (-h).natDegree := by simpa
  have ha' : 0 < (-h).leadingCoeff := by
    rw [leadingCoeff_neg,neg_pos]
    exact ha.lt_of_ne (leadingCoeff_ne_zero.mpr hn)
  obtain ⟨g,hi',hd,hs,hfree⟩ := shift_positive hneg hk' ha'
  refine ⟨g,hi',by simpa using hd,hs,?_⟩
  intro A hA
  apply hfree
  intro x hx y hy n hn he
  rw [eval_neg] at he
  exact (hA y hy x hx n hn (by linarith)).symm

end GroupIntersective
