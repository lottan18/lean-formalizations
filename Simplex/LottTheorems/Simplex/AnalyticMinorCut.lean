import LottTheorems.Simplex.AnalyticExtraction
import LottTheorems.Simplex.AnalyticSieve

/-! # The pointwise gain in the minor-arc cut product

This combines Lemma 4.2 and (7.4). The input to the bound is the normalized
cut norm for each cut at a fixed frequency, and its domination by the
one-edge norm for every crossing edge.
-/

namespace LottTheorems.Simplex
open Finset

/-- Minor-arc saving, before integration over the joint frequency in §7.3.
The exponent γ/L is uniform in P, R, Q and the frequency. -/
theorem minor_cut_product_saving {J : Type*} [Fintype J] [DecidableEq J] {L P : ℕ}
    (β : Fin L → ℝ) {Q R : ℝ} (hL : 0 < L) (hQ : 2 ≤ Q) (hQR : Q ≤ R)
    (hRP : R ≤ (P : ℝ)) (hminor : ¬ JointMajorArc Q R β)
    (A : Fin L → Finset J) (w m : J → ℝ) (γ τ b : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hcover : ∀ e, ∑ j ∈ A e, w j = 1)
    (hm0 : ∀ j, 0 ≤ m j) (hm1 : ∀ j, m j ≤ 1)
    (hc : ∀ e j, j ∈ A e → m j ≤ cutOpNorm (oneEdgeKernel P (-2*β e)) / P)
    (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hτ : b + 2*γ ≤ 2*τ) :
    ∏ j, (m j)^(2*τ*w j) ≤ (40:ℝ)^γ * Q^(-(γ/L)) * ∏ j, (m j)^(b*w j) := by
  obtain ⟨e, he⟩ := minorArc_exists_small_cut β hL hQ hQR hRP hminor
  let u := cutOpNorm (oneEdgeKernel P (-2*β e)) / P
  have hu : 0 ≤ u := div_nonneg (cutOpNorm_nonneg _) (Nat.cast_nonneg _)
  have hqpos : 0 < Q := by linarith
  have hs : u^(2*γ) ≤ (40:ℝ)^γ * Q^(-(γ/L)) := by
    calc
      _ = (u^2)^γ := by rw [Real.rpow_mul hu, Real.rpow_two]
      _ ≤ (40 * Q^(-(1/(L:ℝ))))^γ := Real.rpow_le_rpow (sq_nonneg _) he hγ
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hqpos.le _),
          ← Real.rpow_mul hqpos.le]
        congr 2
        ring
  exact (extract_fractional_cut_edge (A e) w m u γ τ b hw (hcover e) hm0 hm1 hu (hc e)
    hγ hb hτ).trans (mul_le_mul_of_nonneg_right hs (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hm0 j) _))

end LottTheorems.Simplex
