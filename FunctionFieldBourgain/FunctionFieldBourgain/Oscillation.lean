import FunctionFieldBourgain.Basic

/-! Section 5. The square of the oscillation functional takes values in
the extended nonnegative reals, so all inequalities also apply to the
infinite sums on the discrete model. -/
noncomputable section
namespace FunctionFieldBourgain
open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal

structure Times where
  t : ℕ → ℕ
  pos : ∀ i, 0 < t i
  strict : StrictMono t

def block (l r : ℕ) (z : ℕ → ℂ) : ℝ≥0∞ :=
  ⨆ n ∈ Ico l r, ‖z n - z r‖ₑ^2

def oscillation (τ : Times) (m : ℕ) (z : ℕ → ℂ) : ℝ≥0∞ :=
  ∑ j ∈ range m, block (τ.t j) (τ.t (j+1)) z

def maximal (z : ℕ → ℂ) : ℝ≥0∞ := ⨆ n : ℕ, ⨆ _ : 0 < n, ‖z n‖ₑ^2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def energy (μ : Measure Ω) (g : Ω → ℂ) : ℝ≥0∞ := ∫⁻ x, ‖g x‖ₑ^2 ∂μ

def OscBound (μ : Measure Ω) (f : ℕ → Ω → ℂ) (B : ℝ≥0∞) : Prop :=
  ∀ τ m, ∫⁻ x, oscillation τ m (fun n => f n x) ∂μ ≤ B

theorem block_meas {f : ℕ → Ω → ℂ} (hf : ∀ n, AEMeasurable (f n) μ) (l r : ℕ) :
    AEMeasurable (fun x => block l r (fun n => f n x)) μ :=
  AEMeasurable.iSup fun n => AEMeasurable.iSup fun _ =>
    ((hf n).sub (hf r)).enorm.pow_const _

theorem osc_meas {f : ℕ → Ω → ℂ} (hf : ∀ n, AEMeasurable (f n) μ) (τ : Times) (m : ℕ) :
    AEMeasurable (fun x => oscillation τ m (fun n => f n x)) μ :=
  Finset.aemeasurable_fun_sum _ fun _ _ => block_meas hf _ _

theorem osc_congr {z w : ℕ → ℂ} {τ : Times} {m : ℕ}
    (h : ∀ n ≤ τ.t m, z n = w n) :
    oscillation τ m z = oscillation τ m w := by
  apply sum_congr rfl
  intro i hi
  have he := τ.strict.monotone (Nat.succ_le_of_lt (mem_range.mp hi))
  apply iSup_congr
  intro n
  apply iSup_congr
  intro hn
  rw [h n ((mem_Ico.mp hn).2.le.trans he),h _ he]

theorem block_dominate {z : ℕ → ℂ} {l r n : ℕ} (hl : l ≤ n) (hr : n ≤ r) :
    ‖z n - z r‖ₑ^2 ≤ block l r z := by
  rcases hr.eq_or_lt with rfl|ht
  · simp
  · exact le_iSup₂_of_le n (mem_Ico.mpr ⟨hl,ht⟩) le_rfl

theorem enorm_sub_sq_le (u v : ℂ) :
    ‖u-v‖ₑ^2 ≤ 4 * (‖u‖ₑ^2 + ‖v‖ₑ^2) := by
  have h := (show ‖u-v‖ₑ ≤ ‖u‖ₑ + ‖v‖ₑ from enorm_sub_le).trans (add_le_add (le_max_left _ ‖v‖ₑ) (le_max_right ‖u‖ₑ _))
  rw [← two_mul] at h
  apply (pow_le_pow_left₀ (by positivity) h 2).trans
  rw [mul_pow,show (2:ℝ≥0∞)^2 = 4 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖u‖ₑ ‖v‖ₑ with h|h
  · rw [max_eq_right h]
    exact le_add_self
  · rw [max_eq_left h]
    exact le_self_add

end FunctionFieldBourgain
