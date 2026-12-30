import GroupIntersective.Abel
import GroupIntersective.AuxiliaryPositive

/-! Weighted short-interval counts, Proposition 7.2. -/
noncomputable section
open Polynomial MeasureTheory Finset Real
open scoped Classical
namespace GroupIntersective.Sieve

theorem evalR_mono {f : ℤ[X]} {v t : ℝ} (hvt : v ≤ t)
    (hd : ∀ x ∈ Set.Icc v t, 0 ≤ evalR f.derivative x) :
    evalR f v ≤ evalR f t := by
  rw [← sub_nonneg,← derivative_integral f hvt]
  exact setIntegral_nonneg measurableSet_Icc hd

theorem partial_summation (f : ℤ[X]) (P : ℤ → Prop) {v t T B C : ℝ}
    (hvt : v ≤ t) (htT : t ≤ T)
    (h1 : ∀ x ∈ Set.Icc v T, 0 ≤ evalR f.derivative x)
    (h2 : ∀ x ∈ Set.Icc v T, 0 ≤ evalR f.derivative.derivative x)
    (hB : 0 ≤ B)
    (hc : ∀ x ∈ Set.Icc v t, |partialCount P v x - C * (x-v)| ≤ B) :
    |weightedCount f P v t - C * (evalR f t - evalR f v)| ≤ 2 * B * evalR f.derivative T := by
  let F := evalR f.derivative.derivative
  let M := fun x => C * ((x-v) * F x)
  let N := fun x => partialCount P v x * F x
  have hm : Continuous M :=
    continuous_const.mul ((continuous_id.sub continuous_const).mul (continuous_evalR _))
  obtain ⟨hn,hn_int⟩ := discrete_abel f P v t
  have ht : ∀ x ∈ Set.Icc v t, 0 ≤ F x :=
    fun x hx => h2 x ⟨hx.1,hx.2.trans htT⟩
  have hmain : (∫ x in Set.Icc v t, M x) =
      C * ((t-v)*evalR f.derivative t - (evalR f t - evalR f v)) := by
    unfold M F
    rw [integral_const_mul,continuous_abel f hvt]
  have he : |(∫ x in Set.Icc v t, N x - M x)| ≤
      B * (evalR f.derivative t - evalR f.derivative v) := by
    rw [← derivative_integral _ hvt,← integral_const_mul,← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply setIntegral_mono_on (hn.sub hm.integrableOn_Icc).norm
      (continuous_const.mul (continuous_evalR _)).integrableOn_Icc measurableSet_Icc
    intro x hx
    change ‖partialCount P v x * F x - C * ((x-v)*F x)‖ ≤ B*F x
    rw [Real.norm_eq_abs,← mul_assoc,← sub_mul,abs_mul,abs_of_nonneg (ht x hx)]
    exact mul_le_mul_of_nonneg_right (hc x hx) (ht x hx)
  have hpos := h1 t ⟨hvt,htT⟩
  have hpos' := h1 v ⟨le_rfl,hvt.trans htT⟩
  have hle : evalR f.derivative t ≤ evalR f.derivative T :=
    evalR_mono htT (fun x hx => h2 x ⟨hvt.trans hx.1,hx.2⟩)
  have htail := mul_le_mul_of_nonneg_right (hc t ⟨hvt,le_rfl⟩) hpos
  rw [← abs_of_nonneg hpos,← abs_mul] at htail
  rw [integral_sub hn hm.integrableOn_Icc,hmain] at he
  rw [hn_int] at he
  rw [show weightedCount f P v t - C*(evalR f t - evalR f v) =
    (partialCount P v t - C * (t-v)) * evalR f.derivative t -
      (partialCount P v t * evalR f.derivative t - weightedCount f P v t -
        C * ((t-v)*evalR f.derivative t - (evalR f t - evalR f v))) by ring]
  apply (abs_sub _ _).trans
  apply (add_le_add htail he).trans
  rw [abs_of_nonneg hpos]
  nlinarith

/-- Proposition 7.2, equation (7.3). The zero case is
`GroupIntersective.proposition_7_2_zero`. -/
theorem proposition_7_2 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) (hA : FundamentalLemma) :
    ∃ K : ℝ, 0 < K ∧ ∀ ℓ : ℕ, 0 < ℓ → ∀ (U : ℝ) (q : ℕ) (b : ℤ) (v t H : ℝ),
      3 ≤ U → 0 < q → 1 ≤ v → 0 < H → sieveC * log U * log (log U) ≤ log (H/q) →
      Complete (auxiliary hi ℓ) U q → Wq (auxiliary hi ℓ) U q b → v ≤ t → t ≤ v+H →
      let f := auxiliary hi ℓ
      |weightedCount f (allowed f U q b) v t -
        (evalR f t - evalR f v)/q * mainFactor f U q| ≤
          K * sieveError U (H/q) * evalR f.derivative (v+H) := by
  obtain ⟨K,hK,hcount⟩ := equation_A_2 hi hk hA
  refine ⟨2*K,by positivity,?_⟩
  intro ℓ hℓ U q b v t H hU hq hv hH hl hcomp hb hvt ht f
  rw [show (evalR f t - evalR f v) / q * mainFactor f U q =
    (mainFactor f U q / q) * (evalR f t - evalR f v) by ring,mul_assoc 2 K]
  apply partial_summation f _ hvt ht
  · exact fun x hx => (equation_4_4 hi hs hℓ (hv.trans hx.1)).2.1.le
  · exact fun x hx => (equation_4_4 hi hs hℓ (hv.trans hx.1)).2.2.le
  · unfold sieveError
    positivity
  · intro x hx
    rw [show mainFactor f U q / q * (x-v) = (x-v)/q * mainFactor f U q by ring]
    exact hcount ℓ hℓ U q b v x H hU hq hH hl hcomp hb hx.1 (hx.2.trans ht)

end GroupIntersective.Sieve
