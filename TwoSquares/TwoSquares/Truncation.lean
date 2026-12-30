import TwoSquares.Gaussian

/-!
# Positive finite witnesses from a Gaussian transform
Discarded mass is placed at frequency 1. This gives exact normalization
without dividing by a second, truncated partition function.
-/
noncomputable section
namespace TwoSquares
open Finset Real

def normForm (p : ℕ × ℕ) : ℕ := p.1^2 + p.2^2

def freq (p : ℕ × ℕ) (v : ℕ) : ℕ := v^2 * normForm p

def cutoff (N : ℕ) (p : ℕ × ℕ) (v : ℕ) : ℕ :=
  if 0 < freq p v ∧ freq p v ≤ N then freq p v else 1

theorem freq_repr (p : ℕ × ℕ) (v : ℕ) : Representable (freq p v) := by
  refine ⟨(v : ℤ) * p.1, (v : ℤ) * p.2, ?_⟩
  unfold freq normForm
  push_cast
  ring

theorem one_mem {N : ℕ} (hn : 1 ≤ N) : 1 ∈ spectrum N := by
  refine mem_spectrum.mpr ⟨⟨le_rfl, hn⟩, 1, 0, ?_⟩
  norm_num

theorem cutoff_mem {N : ℕ} (hn : 1 ≤ N) (p : ℕ × ℕ) (v : ℕ) :
    cutoff N p v ∈ spectrum N := by
  unfold cutoff
  split
  · exact mem_spectrum.mpr ⟨by omega, freq_repr _ _⟩
  · exact one_mem hn

def atom (H : ℝ) (N : ℕ) (p : ℕ × ℕ) (d v : ℕ) : ℝ :=
  if d = cutoff N p v then gauss H v else 0

def weight (H : ℝ) (N : ℕ) (p : ℕ × ℕ) (d : ℕ) : ℝ := ∑' v, atom H N p d v

theorem atom_nonneg (H : ℝ) (N : ℕ) (p : ℕ × ℕ) (d v : ℕ) : 0 ≤ atom H N p d v :=
  ite_nonneg (gauss_pos _ _).le le_rfl

theorem atom_summable {H : ℝ} (h : 0 < H) (N : ℕ) (p : ℕ × ℕ) (d : ℕ) :
    Summable (atom H N p d) := by
  apply Summable.of_nonneg_of_le (atom_nonneg _ _ _ _) _ (gauss_summable h)
  intro v
  unfold atom
  split
  · exact le_rfl
  · exact (gauss_pos H v).le

theorem weight_apply {H : ℝ} (h : 0 < H) {N : ℕ} (hn : 1 ≤ N) (p : ℕ × ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ spectrum N, weight H N p d * f d = ∑' v, gauss H v * f (cutoff N p v) := by
  have hsum : ∀ d ∈ spectrum N, Summable (fun v ↦ atom H N p d v * f d) :=
    fun d _ ↦ (atom_summable h N p d).mul_right _
  unfold weight
  simp_rw [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum hsum]
  apply tsum_congr
  intro v
  simp [atom, ite_mul, sum_ite_eq', cutoff_mem hn p v]

theorem cosine_summable {H : ℝ} (h : 0 < H) (f : ℕ → ℕ) (θ : ℝ) :
    Summable (fun v ↦ gauss H v * cosine (f v) θ) := by
  refine Summable.of_norm_bounded (gauss_summable h) fun v ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss_pos _ _)]
  exact mul_le_of_le_one_right (gauss_pos _ _).le (Real.abs_cos_le_one _)

def lost (H : ℝ) (N v : ℕ) : ℝ :=
  (if v = 0 then 1 else 0) + 2 * tailFactor H N * ratio H ^ v

def loss (H : ℝ) (N : ℕ) : ℝ :=
  1 + 2 * tailFactor H N * (1 + 2 * H^2)

theorem lost_nonneg (H : ℝ) (N v : ℕ) : 0 ≤ lost H N v := by
  unfold lost tailFactor ratio
  split <;> positivity

theorem lost_sum {H : ℝ} (h : 0 < H) (N : ℕ) :
    Summable (lost H N) ∧ ∑' v, lost H N v ≤ loss H N := by
  obtain ⟨h₀, h₁⟩ := ratio_bounds h
  have ha : Summable (fun v : ℕ ↦ if v = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by simp)
  have hb := (summable_geometric_of_lt_one h₀ h₁).mul_left (2 * tailFactor H N)
  refine ⟨ha.add hb, ?_⟩
  unfold lost loss
  rw [Summable.tsum_add ha hb, tsum_ite_eq, tsum_mul_left]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (ratio_sum_le h) (by
    unfold tailFactor
    positivity)) _

theorem pointwise_error {H : ℝ} (h : 0 < H) (N : ℕ) (p : ℕ × ℕ)
    (hp : 0 < normForm p) (hm : (normForm p : ℝ) ≤ 8 * H^2) (θ : ℝ) (v : ℕ) :
    gauss H v * cosine (freq p v) θ ≤
    gauss H v * cosine (cutoff N p v) θ + lost H N v := by
  have hdiff : gauss H v * cosine (freq p v) θ ≤
      gauss H v * cosine (cutoff N p v) θ + 2 * gauss H v := by
    have hd : cosine (freq p v) θ - cosine (cutoff N p v) θ ≤ 2 :=
      sub_le_iff_le_add.mpr (by
        unfold cosine
        linarith [Real.cos_le_one (2 * π * (freq p v : ℝ) * θ),
          Real.neg_one_le_cos (2 * π * (cutoff N p v : ℝ) * θ)])
    linarith [mul_le_mul_of_nonneg_left hd (gauss_pos H v).le]
  by_cases hv : v = 0
  · apply hdiff.trans
    apply add_le_add_right
    simp only [lost, gauss, hv, ↓reduceIte, pow_zero, mul_one]
    have ht : 0 < tailFactor H N := exp_pos _
    linarith
  have hf : 0 < freq p v := Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hv) _) hp
  by_cases hle : freq p v ≤ N
  · rw [show cutoff N p v = freq p v from if_pos ⟨hf, hle⟩]
    exact le_add_of_nonneg_right (lost_nonneg H N v)
  · apply hdiff.trans
    apply add_le_add_right
    simp only [lost, if_neg hv, zero_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (gauss_tail h hm (lt_of_not_ge hle)) (by norm_num)

def series (H : ℝ) (p : ℕ × ℕ) (θ : ℝ) : ℝ :=
  ∑' v, gauss H v * cosine (freq p v) θ

theorem truncation_error {H : ℝ} (h : 0 < H) {N : ℕ} (hn : 1 ≤ N) (p : ℕ × ℕ)
    (hp : 0 < normForm p) (hm : (normForm p : ℝ) ≤ 8 * H^2) (θ : ℝ) :
    series H p θ ≤ (∑ d ∈ spectrum N, weight H N p d * cosine d θ) + loss H N := by
  rw [weight_apply h hn p (fun d ↦ cosine d θ)]
  obtain ⟨hl, he⟩ := lost_sum h N
  have hc := cosine_summable h (cutoff N p) θ
  have hi := (cosine_summable h (freq p) θ).tsum_le_tsum
    (pointwise_error h N p hp hm θ) (hc.add hl)
  rw [Summable.tsum_add hc hl] at hi
  exact hi.trans (add_le_add_right he _)

end TwoSquares
