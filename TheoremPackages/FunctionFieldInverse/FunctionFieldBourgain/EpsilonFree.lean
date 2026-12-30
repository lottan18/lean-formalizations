import FunctionFieldBourgain.Foliations

/-! Appendix C, Theorem C.1. The ε-free inverse estimate at a maximal
exponent, using the fixed-accuracy part of Lê–Liu–Wooley. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F : Type*} {ι : Type} [Field F] [Fintype F] [Fintype ι] {p : ℕ} [Fact p.Prime]
  {r : ι → ℕ}

theorem degree_bound_fixed (hl : Preliminary F p) (hi : Injective r) (hr : ∀ i, 0 < r i) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ (β : ι → Torus F) (i : ι),
      StarMax p r i → ∀ g, Reduced g (β i) → ∀ η : ℝ, 0 ≤ η →
      threshold F η ≤ ‖weyl r g.natDegree β‖ₑ → (g.natDegree:ℝ) ≤ U*η + V := by
  obtain ⟨c,C,hc,hC,N,hN⟩ := hl _ r hi hr
  let κ := min c (1/(3*C))
  have hκ : 0 < κ := by unfold κ; positivity
  refine ⟨1/κ,N+1,by positivity,by positivity,?_⟩
  intro β i hs g hg η hη he
  let m := g.natDegree
  by_contra! hu
  change 1/κ*η + (N+1) < (m:ℝ) at hu
  have hm : N < m := by
    have hh : (N:ℝ) < m := by linarith [show 0 ≤ 1/κ*η by positivity]
    exact_mod_cast hh
  have hm' : 0 < m := (Nat.zero_le _).trans_lt hm
  by_cases h₁ : r i = 1
  · have hv : ¬ Close g.natDegree (β i) := by
      intro hz
      have hv := kills_of_close hg.1 hg.2.1 (fun x hx hd =>
        hz x (mem_ball.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hd))))
      have hdiv : g ∣ 1 := hg.2.2 1 (by intro y _; simp [hv])
      have hh := natDegree_le_of_dvd hdiv one_ne_zero
      rw [natDegree_one] at hh
      exact hm'.not_ge hh
    rw [linear_vanish hi hr hs h₁ β hv,enorm_zero] at he
    exact ((threshold_pos F η).not_ge he).elim
  have hk : 2 ≤ r i := by have := hr i; omega
  have hv : η < m*κ := by
    rw [div_mul_eq_mul_div,one_mul] at hu
    exact (div_lt_iff₀ hκ).mp (by linarith [show (0:ℝ) ≤ N by positivity])
  have hη' : η ≤ c*m := hv.le.trans (by rw [mul_comm c]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have hκ' : κ*(3*C) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hL : (1:ℝ)/3*m+C*η < m := by
    linarith [mul_le_mul_of_nonneg_right hκ' (show (0:ℝ) ≤ m by positivity),
      mul_lt_mul_of_pos_left hv hC,show (0:ℝ) < m from Nat.cast_pos.mpr hm']
  obtain ⟨u,hm₁,hd,ha⟩ := hN m hm.le β η hη hη' he i hs
  exact hL.not_ge (denominator_obstruction hg ⟨u,hm₁.1,hd,ha⟩ (Nat.mul_le_mul_right m hk))

theorem degree_bound (hl : LLW F p) (hi : Injective r) (hr : ∀ i, 0 < r i) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ (β : ι → Torus F) (i : ι),
      StarMax p r i → ∀ g, Reduced g (β i) → ∀ η : ℝ, 0 ≤ η →
      threshold F η ≤ ‖weyl r g.natDegree β‖ₑ → (g.natDegree:ℝ) ≤ U*η + V :=
  degree_bound_fixed hl.preliminary hi hr

variable [CharP F p]

theorem epsilonfree_fixed (hl : Preliminary F p) : EpsilonFree F p := by
  intro ι _ r hi hr
  obtain ⟨c,C,hc,hC,N,hN⟩ := hl _ r hi hr
  obtain ⟨U,V,hU,hV,hΔ⟩ := short_scale_fixed hl (r:=shadowMap p r)
    Subtype.val_injective shadow_pos
  obtain ⟨U',V',hU',hV',hd⟩ := degree_bound_fixed hl (r:=shadowMap p r)
    Subtype.val_injective shadow_pos
  let κ := min c (1/(3*C))
  have hκ : 0 < κ := by unfold κ; positivity
  refine ⟨κ,U+U',V+V'+1,hκ,by positivity,by positivity,N+1,?_⟩
  intro n hn α η hη hu he i hs
  have hη' : η ≤ c*n := hu.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hκ' : κ*(3*C) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hL : (1:ℝ)/3*n+C*η < n := by
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
    linarith [mul_le_mul_of_nonneg_right hκ' hn'.le,mul_le_mul_of_nonneg_left hu hC.le]
  obtain ⟨g,hg,hgd,hga⟩ := hN n (by omega) α η hη hη' he i hs
  have hn' : g.natDegree ≤ n := Nat.cast_le.mp (hgd.trans hL.le)
  let j := liftIndex p hr i
  have hsj := hs.lift hr
  have hdeg : (g.natDegree:ℝ) ≤ U'*η + V' := by
    obtain ⟨y,_,hy⟩ := foliate_second hr i hg.1 hn' hL hga
    rw [av_expand p] at hy
    apply hd _ j hsj g _ η hη (he.trans hy)
    unfold j
    rw [top_coefficient hi hr hs,update_self,one_pow]
    have h₀ (β : Torus F) : multiplyFreq β 1 = β :=
      LinearMap.ext fun x => by simp
    rw [h₀]
    exact hg
  apply upgrade hg.1 (by linarith [mul_nonneg hU.le hη])
  intro d hgap
  have h₁ := gap_small hg.1 (hr i) hga hL hgap
  obtain ⟨z,_,hz⟩ := foliate_first (r:=r) (α:=α) i hg.1 hn'
  rw [av_expand p] at hz
  have h₂ := hΔ _ d h₁ _ η hη (he.trans hz) j hsj
  unfold j at h₂
  rw [top_coefficient hi hr hs,update_self] at h₂
  have h₃ := h₂ (shift_gap hg.1 hgap (h₁.trans_le
    (Nat.le_mul_of_pos_left _ (hr i))))
  linarith

theorem epsilonfree31 (hl : LLW F p) : EpsilonFree F p :=
  epsilonfree_fixed hl.preliminary

end FunctionFieldBourgain
