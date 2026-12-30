import Progressions.BadPrimeKernel
import Progressions.SieveLimit
import Progressions.SelbergProduct
import Progressions.EulerExpand
import Progressions.PETRoots

/-! The scalar asymptotic, uniform in the number of shifts up to K.
We may retain all frequencies using the integrable envelope. The
finite Euler identity is exact at the truncation R^(log R). -/
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace Progressions.Selberg
open PrimeBounds
variable {w u : ℝ}
def rangeAt (w u : ℝ) (X : ℕ) := (size w X : ℝ)^u

theorem range_grows (hw : 0 < w) (hw' : w ≤ 1) (hu : 0 < u) :
    Tendsto (rangeAt w u) atTop atTop :=
  (tendsto_rpow_atTop hu).comp (tendsto_natCast_atTop_atTop.comp (size_large hw hw'))

theorem cutoff_large (hw : 0 < w) (hw' : w ≤ 1) (hu : 0 < u) :
    ∀ᶠ X in atTop, 1 < rangeAt w u X ∧
      rangeAt w u X ≤ rangeAt w u X ^ Real.log (rangeAt w u X) ∧
      (level w X:ℝ) ≤ rangeAt w u X := by
  have hg := range_grows hw hw' hu
  have hh := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))))
  filter_upwards [hg.eventually (eventually_gt_atTop 1),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1),
    hh.eventually (eventually_ge_atTop 0),log_large 1,size_sq hw hw',eventually_gt_atTop 1,
    (size_large hw hw').eventually (log_small 1 hu (by norm_num : (0:ℝ)<1/2))]
    with X hR hR' hh' hlog hN hX hs
  refine ⟨hR,?_,?_⟩
  · exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hR.le hR')
  have h := Real.log_pos hlog
  have hl : 0 ≤ Real.log (Real.log (Real.log X)) := hh'
  have he := (Nat.floor_le (mul_nonneg hw.le hl)).trans (mul_le_of_le_one_left hl hw')
  have hl' := Real.log_le_self h.le
  have hm := Real.log_le_self (zero_lt_one.trans hlog).le
  rw [pow_one] at hs
  refine he.trans (hl'.trans (hm.trans ?_))
  unfold rangeAt
  linarith [size_log hX hN]

def pairAt (w u : ℝ) (X : ℕ) := windowCore (level w X) (rangeAt w u X)

lemma comparison {α : Type} [Fintype α] [DecidableEq α] {K w b : ℕ} {R : ℝ}
    (hR : 1 < R) (hK : Fintype.card α ≤ K) (hw : (w:ℝ) ≤ R^Real.log R)
    (hb : Nat.Coprime (primorial w) b) (h : α → ℤ) (t : α → Plane) :
    ‖integrand (smallPrimes (R^Real.log R)) ψ (primorial w) b R h t -
      ∏ i, component (windowCore w R) (t i)‖ ≤
      (Real.exp (cost K * (squareTail w + badMass w (R ^ Real.log R) h)) - 1) *
        ∏ i, ‖component (windowCore w R) (t i)‖ := by
  have he : (∏ i, component (windowCore w R) (t i)) =
      kernel ψ t * (∏ i, windowCore w R (t i)) := by
    simp only [component,kernel,prod_mul_distrib]
  rw [integrand_window hR hw hb.symm,← he,← mul_sub_one,norm_mul,norm_prod,mul_comm]
  exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr
    (windowRatio_bound hR hK w b h t)) (prod_nonneg fun _ _ => norm_nonneg _)

theorem main_of_limit (hw : 0 < w) (hw' : w ≤ 1)
    (hlim : ∀ u : ℝ, 0 < u →
      Tendsto (fun X => ∫ v, component (pairAt w u X) v) atTop (𝓝 1) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X in atTop, Integrable (component (pairAt w u X)) ∧
        (∫ v, ‖component (pairAt w u X) v‖) ≤ C) :
    MainEstimate w χ := by
  intro K
  refine ⟨1,zero_lt_one,?_⟩
  intro u hu _
  obtain ⟨hl,C,hC,hi⟩ := hlim u hu
  obtain ⟨A,hA,ha⟩ := uniform_error (f:=fun X => component (pairAt w u X)) hC hi hl
    (Reference.level_grows hw) K
  refine ⟨A,hA,?_⟩
  intro ε he
  filter_upwards [ha ε he,cutoff_large hw hw' hu] with X hX hx
  intro α inst hK b hb h _
  classical
  let R := rangeAt w u X
  let Z := R ^ Real.log R
  have hp : ∀ p ∈ smallPrimes Z, Nat.Prime p := fun _ hp => (mem_smallPrimes.mp hp).1
  have hc : ∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R → p ∈ smallPrimes Z :=
    fun p h₁ h₂ => mem_smallPrimes.mpr ⟨h₁,h₂.trans hx.2.1⟩
  have hm := main_eq_integral cutoff inversion hx.1 hp hc (primorial (level w X)) b h
  have ht := hX hK _ _ (integrand_integrable ψ hx.1 hp (primorial (level w X)) b h)
    (badMass_nonneg _ _ h) (comparison hx.1 hK (hx.2.2.trans hx.2.1) hb h)
  rw [← hm,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at ht
  exact ht

end Progressions.Selberg
