import TwoSquares.Truncation

/-!
# Assembly of the finite witness
The real cosine transform is the real part of the exponential transform.
The finite spatial law may be the normalized product of two samples of U.
-/
noncomputable section
namespace TwoSquares
open Finset Real

/-- Any positive spatial probability law on points with 0 < x²+y² ≤ 8H². -/
structure Window (H : ℝ) where
  points : Finset (ℕ × ℕ)
  w : ℕ × ℕ → ℝ
  nonneg : ∀ p ∈ points, 0 ≤ w p
  mass : ∑ p ∈ points, w p = 1
  lower : ∀ p ∈ points, 0 < normForm p
  upper : ∀ p ∈ points, (normForm p : ℝ) ≤ 8 * H^2

namespace Window
variable {H : ℝ} (D : Window H)

/-- Spatial averaging commutes with the finite frequency sum. -/
def coeff (N d : ℕ) : ℝ := (∑ p ∈ D.points, D.w p * weight H N p d) / Z H

theorem coeff_apply (N : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ spectrum N, D.coeff N d * f d =
    (∑ p ∈ D.points, D.w p * ∑ d ∈ spectrum N, weight H N p d * f d) / Z H := by
  simp only [coeff, div_mul_eq_mul_div, ← sum_div, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem coeff_mass (h : 0 < H) {N : ℕ} (hn : 1 ≤ N) :
    ∑ d ∈ spectrum N, D.coeff N d = 1 := by
  have h0 (p : ℕ × ℕ) : ∑ d ∈ spectrum N, weight H N p d = Z H := by
    simpa only [Z, mul_one] using weight_apply h hn p (fun _ ↦ 1)
  have hw := D.coeff_apply N (fun _ ↦ 1)
  simp only [mul_one, h0, ← sum_mul, D.mass, one_mul, div_self (Z_pos h).ne'] at hw
  exact hw

def transform (θ : ℝ) : ℝ :=
  (∑ p ∈ D.points, D.w p * series H p θ) / Z H

theorem transform_zero (h : 0 < H) : D.transform 0 = 1 := by
  have hz (p : ℕ × ℕ) : series H p 0 = Z H := by simp [series, Z]
  simp only [transform, hz, ← sum_mul, D.mass, one_mul, div_self (Z_pos h).ne']

theorem transform_le (h : 0 < H) {N : ℕ} (hn : 1 ≤ N) (θ : ℝ) :
    D.transform θ ≤ (∑ d ∈ spectrum N, D.coeff N d * cosine d θ) + loss H N / Z H := by
  rw [D.coeff_apply N (fun d ↦ cosine d θ), ← add_div]
  apply div_le_div_of_nonneg_right _ (Z_pos h).le
  have hsum := sum_le_sum (s := D.points) fun p hp ↦
    mul_le_mul_of_nonneg_left (truncation_error h hn p (D.lower p hp) (D.upper p hp) θ)
      (D.nonneg p hp)
  simpa only [mul_add, sum_add_distrib, ← sum_mul, D.mass, one_mul] using hsum

theorem finite_witness (h : 0 < H) {N : ℕ} (hn : 1 ≤ N) {η : ℝ}
    (he : ∀ θ : ℝ, -η ≤ D.transform θ) :
    Witness N (η + loss H N / Z H) (D.coeff N) where
  nonneg d := by
    refine div_nonneg (sum_nonneg fun p hp ↦ mul_nonneg (D.nonneg p hp) ?_) (Z_pos h).le
    exact tsum_nonneg (atom_nonneg _ _ _ _)
  supported d hd := by
    have hw (p : ℕ × ℕ) : weight H N p d = 0 := by
      have hz (v : ℕ) : d ≠ cutoff N p v := fun heq ↦ hd (heq.symm ▸ cutoff_mem hn p v)
      simp [weight, atom, hz]
    simp [coeff, hw]
  mass := D.coeff_mass h hn
  estimate θ := by
    rw [re_transform]
    linarith [he θ, D.transform_le h hn θ]

end Window

theorem Witness.mono {N : ℕ} {a b : ℝ} {c : ℕ → ℝ} (hw : Witness N a c) (hab : a ≤ b) :
    Witness N b c :=
  ⟨hw.nonneg, hw.supported, hw.mass, fun θ ↦ (neg_le_neg hab).trans (hw.estimate θ)⟩

theorem trivial_witness {N : ℕ} (hn : 1 ≤ N) :
    Witness N 1 (fun d ↦ if d = 1 then 1 else 0) where
  nonneg d := by split <;> norm_num
  supported d hd := if_neg (by intro he; subst d; exact hd (one_mem hn))
  mass := by simp [one_mem hn]
  estimate θ := by
    rw [re_transform]
    simpa [ite_mul, one_mem hn, cosine] using Real.neg_one_le_cos (2 * π * θ)

end TwoSquares
