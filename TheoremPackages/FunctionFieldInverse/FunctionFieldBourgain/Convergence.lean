import FunctionFieldBourgain.Oscillation
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Section 5, oscillation implies pointwise convergence. An infinite
tail of positive integrated diameter would yield arbitrarily many
successive disjoint time blocks with positive oscillation. -/
noncomputable section
namespace FunctionFieldBourgain
open MeasureTheory Finset Filter Topology
open scoped ENNReal

def spanSq (l r : ℕ) (z : ℕ → ℂ) : ℝ≥0∞ :=
  ⨆ n ∈ Icc l r, ‖z n - z l‖ₑ^2

def tailSq (l : ℕ) (z : ℕ → ℂ) : ℝ≥0∞ :=
  ⨆ k : ℕ, spanSq l (l+k+1) z

theorem span_mono (l : ℕ) (z : ℕ → ℂ) : Monotone (fun r => spanSq l r z) := by
  intro a b h
  exact iSup₂_le fun n hn => le_iSup₂_of_le n (mem_Icc.mpr
    ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans h⟩) le_rfl

theorem span_le_block (l r : ℕ) (z : ℕ → ℂ) : spanSq l r z ≤ 8 * block l r z := by
  refine iSup₂_le fun n hn => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
  rw [show z n - z l = z n - z r - (z l - z r) by abel]
  apply (enorm_sub_sq_le _ _).trans
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (block_dominate h₁ h₂) (block_dominate le_rfl (h₁.trans h₂)))
    (by positivity : (0:ℝ≥0∞) ≤ 4)).trans_eq
  rw [← two_mul,← mul_assoc]
  norm_num

theorem cauchy_of_tail {z : ℕ → ℂ} (h : (⨅ i : ℕ, tailSq (i+1) z) = 0) : CauchySeq z := by
  apply EMetric.cauchySeq_iff'.mpr
  intro ε hε
  have hex : ∃ i : ℕ, tailSq (i+1) z < ε^2 := by
    by_contra! he
    exact (not_le_of_gt (ENNReal.pow_pos hε 2)) ((le_iInf he).trans_eq h)
  obtain ⟨i,hi⟩ := hex
  refine ⟨i+1,fun n hn => ?_⟩
  have h' : ‖z n - z (i+1)‖ₑ^2 ≤ tailSq (i+1) z :=
    le_iSup_of_le n (le_iSup₂_of_le n (mem_Icc.mpr ⟨hn,by omega⟩) le_rfl)
  rw [edist_eq_enorm_sub]
  exact lt_of_not_ge fun hge => (not_le_of_gt (h'.trans_lt hi)) (pow_le_pow_left₀ hε.le hge 2)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ} {B : ℝ≥0∞}

theorem span_meas (hf : ∀ n, AEMeasurable (f n) μ) (l r : ℕ) :
    AEMeasurable (fun x => spanSq l r (fun n => f n x)) μ :=
  AEMeasurable.iSup fun n => AEMeasurable.iSup fun _ =>
    ((hf n).sub (hf l)).enorm.pow_const _

theorem osc_implies_ae (hf : ∀ n, AEMeasurable (f n) μ) (hb : B ≠ ∞)
    (ho : OscBound μ f B) :
    ∀ᵐ x ∂μ, ∃ c : ℂ, Tendsto (fun n => f n x) atTop (𝓝 c) := by
  let t (x : Ω) := ⨅ i : ℕ, tailSq (i+1) (fun n => f n x)
  have ht : AEMeasurable t μ := AEMeasurable.iInf fun i =>
    AEMeasurable.iSup fun k => span_meas hf _ _
  have hz : ∫⁻ x, t x ∂μ = 0 := by
    by_contra h
    obtain ⟨δ,hδ,hδ'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (pos_of_ne_zero h)
    have hnext (l : ℕ) (hl : 0 < l) :
        ∃ r : ℕ, l < r ∧ (δ:ℝ≥0∞) ≤ 8 * ∫⁻ x, block l r (fun n => f n x) ∂μ := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
      have hle : (δ:ℝ≥0∞) < ∫⁻ x, tailSq (i+1) (fun n => f n x) ∂μ :=
        hδ'.trans_le (lintegral_mono fun x => iInf_le _ i)
      unfold tailSq at hle
      rw [lintegral_iSup' (fun k => span_meas hf _ _)
        (Filter.Eventually.of_forall (fun x _ _ hab => span_mono _ _ (by omega)))] at hle
      obtain ⟨k,hk⟩ := lt_iSup_iff.mp hle
      refine ⟨i+1+k+1,by omega,hk.le.trans ?_⟩
      rw [← lintegral_const_mul' _ _ (by norm_num)]
      exact lintegral_mono fun x => span_le_block _ _ _
    choose r hr hr' using fun l => hnext (l+1) (Nat.succ_pos l)
    let u : ℕ → ℕ := Nat.rec 0 (fun _ j => r j - 1)
    have hu (n : ℕ) : u (n+1) + 1 = r (u n) := by
      change r (u n) - 1 + 1 = _
      have := hr (u n)
      omega
    let τ : Times := ⟨fun n => u n + 1,fun _ => Nat.succ_pos _,strictMono_nat_of_lt_succ
      (fun n => by rw [hu]; exact hr (u n))⟩
    have hh (m : ℕ) : (m:ℝ≥0∞)*δ ≤ 8*B := by
      have hs := ho τ m
      unfold oscillation at hs
      rw [lintegral_finsetSum' _ (fun _ _ => block_meas hf _ _)] at hs
      apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ≥0∞) ≤ 8))
      rw [mul_sum]
      have he : (m:ℝ≥0∞) * δ = ∑ _i ∈ range m, (δ:ℝ≥0∞) := by simp
      rw [he]
      apply sum_le_sum
      intro j _
      simp only [τ,hu]
      exact hr' (u j)
    have hl := iSup_le hh
    rw [← ENNReal.iSup_mul,ENNReal.iSup_natCast,ENNReal.top_mul hδ.ne'] at hl
    exact (ENNReal.mul_ne_top (by norm_num : (8:ℝ≥0∞) ≠ ∞) hb) (top_unique hl)
  filter_upwards [(lintegral_eq_zero_iff' ht).mp hz] with x hx
  exact cauchySeq_tendsto_of_complete (cauchy_of_tail hx)

end FunctionFieldBourgain
