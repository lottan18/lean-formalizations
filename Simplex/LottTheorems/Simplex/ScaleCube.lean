import LottTheorems.Simplex.Geometry
import LottTheorems.Simplex.ScaleVariance

/-! # Smaller-scale subcubes in the induction in Section 9
Lott–Magyar–Ponagandla, arXiv:2609.13126v4. -/
namespace LottTheorems.Simplex
open Finset
noncomputable section

/-- Reindex q{0,…,ℓ−1}ᵈ by the paper's box [ℓ]ᵈ. -/
def cubeShift {d : ℕ} (q : ℕ) (u : Point d) : Point d := fun j ↦ (q:ℤ)*(u j-1)

/-- After translating and dividing the subcube by −q, the corresponding subset of [ℓ]ᵈ. -/
def spacedSlice {d : ℕ} (A : Finset (Point d)) (x : Point d) (q ℓ : ℕ) :=
  (box d ℓ).filter (fun u ↦ x - cubeShift q u ∈ A)

theorem spacedSlice_no_copy {K d : ℕ} {Δ : Fin K → Point d} {A : Finset (Point d)}
    (hA : ¬HasSimilarCopy Δ A) (x : Point d) {q : ℕ} (hq : 0 < q) (ℓ : ℕ) :
    ¬HasSimilarCopy Δ (spacedSlice A x q ℓ) := by
  intro h
  let a : Point d := fun j ↦ x j + q
  have ha (u : Point d) : dilateTranslate a (-(q : ℤ)) u = x-cubeShift q u := by
    funext j
    simp only [dilateTranslate, a, Pi.sub_apply, cubeShift]
    ring
  apply hA
  apply (h.dilateTranslate_image a (q := -(q:ℤ)) (by exact neg_ne_zero.mpr (by exact_mod_cast hq.ne'))).mono
  intro z hz
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
  rw [ha]
  exact (mem_filter.mp hu).2

theorem cubeShift_mem_enlarged {d N q ℓ : ℕ} {a u : Point d} (ha : a ∈ box d N)
    (hu : u ∈ box d ℓ) : a + cubeShift q u ∈ box d (N+q*ℓ) := by
  apply mem_box.mpr
  intro j
  obtain ⟨ha1, ha2⟩ := mem_box.mp ha j
  obtain ⟨hu1, hu2⟩ := mem_box.mp hu j
  have hq : 0 ≤ (q : ℤ) := by positivity
  simp only [Pi.add_apply, cubeShift, Nat.cast_add, Nat.cast_mul]
  constructor
  · linarith [mul_nonneg hq (show 0 ≤ u j-1 by omega)]
  · linarith [mul_le_mul_of_nonneg_left (show u j-1 ≤ (ℓ:ℤ) by omega) hq]

theorem localDensity_eq_spacedSlice {d : ℕ} (A : Finset (Point d)) (x : Point d) (q ℓ : ℕ) :
    localDensity (box d ℓ) (cubeShift q) A x = ((spacedSlice A x q ℓ).card : ℝ)/(ℓ:ℝ)^d := by
  classical
  simp only [localDensity, spacedSlice, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    card_box, Nat.cast_pow]

/-- The cap on each translated subcube follows from the inductive bound at ℓ. -/
theorem localDensity_le_of_smaller_scale {K d q ℓ : ℕ} {Δ : Fin K → Point d}
    {A : Finset (Point d)} (hA : ¬HasSimilarCopy Δ A) (hq : 0 < q) (hℓ : 0 < ℓ)
    {M c : ℝ} (hind : ∀ B : Finset (Point d), B ⊆ box d ℓ → ¬HasSimilarCopy Δ B →
      (B.card:ℝ) ≤ M*(ℓ:ℝ)^((d:ℝ)-c)) (x : Point d) :
    localDensity (box d ℓ) (cubeShift q) A x ≤ M / (ℓ:ℝ)^c := by
  have h := hind (spacedSlice A x q ℓ) (filter_subset _ _) (spacedSlice_no_copy hA x hq ℓ)
  have hl : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  rw [localDensity_eq_spacedSlice]
  apply (div_le_iff₀ (pow_pos hl d)).mpr
  rw [Real.rpow_sub hl, Real.rpow_natCast] at h
  exact h.trans_eq (by ring)

/-- The normalized cap α(N/ℓ)^c appearing before (9.2). -/
theorem smaller_scale_density_cap {K d q ℓ N : ℕ} {Δ : Fin K → Point d}
    {A : Finset (Point d)} (hA : ¬HasSimilarCopy Δ A) (hq : 0 < q) (hℓ : 0 < ℓ)
    {M c α : ℝ} (hM : M ≤ α*(N:ℝ)^c)
    (hind : ∀ B : Finset (Point d), B ⊆ box d ℓ → ¬HasSimilarCopy Δ B →
      (B.card:ℝ) ≤ M*(ℓ:ℝ)^((d:ℝ)-c)) (x : Point d) :
    localDensity (box d ℓ) (cubeShift q) A x ≤ α*((N:ℝ)/ℓ)^c := by
  have h := localDensity_le_of_smaller_scale hA hq hℓ hind x
  rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_div_assoc]
  exact h.trans (div_le_div_of_nonneg_right hM (Real.rpow_nonneg (Nat.cast_nonneg ℓ) c))

/-- Formula (9.5) for the actual box convolution and the actual forbidden set. -/
theorem smaller_scale_balanced_variance {K d q ℓ N : ℕ} {Δ : Fin K → Point d}
    {A : Finset (Point d)} (hsub : A ⊆ box d N) (hA : ¬HasSimilarCopy Δ A)
    (hq : 0 < q) (hℓ : 0 < ℓ) {M c α : ℝ} (hM : M ≤ α*(N:ℝ)^c)
    (hcard : (A.card:ℝ) = α*(N:ℝ)^d)
    (hind : ∀ B : Finset (Point d), B ⊆ box d ℓ → ¬HasSimilarCopy Δ B →
      (B.card:ℝ) ≤ M*(ℓ:ℝ)^((d:ℝ)-c)) :
    ∑ x ∈ box d (N+q*ℓ),
        (localDensity (box d ℓ) (cubeShift q) A x -
         α*localDensity (box d ℓ) (cubeShift q) (box d N) x)^2 ≤
      2*α^2*(N:ℝ)^d*(((N:ℝ)/ℓ)^c-1) + 4*α^2*((((N+q*ℓ:ℕ):ℝ)^d)-(N:ℝ)^d) := by
  have hs : (box d ℓ).Nonempty := card_pos.mp (by rw [card_box]; positivity)
  simpa only [card_box, Nat.cast_pow] using
    balanced_localDensity_variance hs (cubeShift q) A (box d N) (box d (N+q*ℓ)) hsub
      (fun _ ha _ hu ↦ cubeShift_mem_enlarged ha hu)
      (by simpa only [card_box, Nat.cast_pow] using hcard)
      (fun x _ ↦ smaller_scale_density_cap hA hq hℓ hM hind x)

/-- The whole-lattice version of (9.5), including its relative boundary loss qℓ/N. -/
theorem smaller_scale_variance_relative {K d q ℓ N : ℕ} {Δ : Fin K → Point d}
    {A : Finset (Point d)} (hsub : A ⊆ box d N) (hA : ¬HasSimilarCopy Δ A)
    (hq : 0 < q) (hℓ : 0 < ℓ) (hqℓ : q*ℓ ≤ N) {M c α : ℝ} (hM : M ≤ α*(N:ℝ)^c)
    (hcard : (A.card:ℝ) = α*(N:ℝ)^d)
    (hind : ∀ B : Finset (Point d), B ⊆ box d ℓ → ¬HasSimilarCopy Δ B →
      (B.card:ℝ) ≤ M*(ℓ:ℝ)^((d:ℝ)-c)) :
    ∑' x, (localDensity (box d ℓ) (cubeShift q) A x -
      α*localDensity (box d ℓ) (cubeShift q) (box d N) x)^2 ≤
      α^2*(N:ℝ)^d*(2*(((N:ℝ)/ℓ)^c-1)+4*(2^d-1)*(((q*ℓ:ℕ):ℝ)/N)) := by
  have hN : (0:ℝ) < N := by exact_mod_cast (Nat.mul_pos hq hℓ).trans_le hqℓ
  have hB : ∀ a ∈ box d N, ∀ u ∈ box d ℓ, a + cubeShift q u ∈ box d (N+q*ℓ) :=
    fun _ ha _ hu ↦ cubeShift_mem_enlarged ha hu
  rw [tsum_eq_sum (s := box d (N+q*ℓ)) (fun x hx ↦ by
    rw [localDensity_eq_zero_off _ A _ (fun a ha ↦ hB a (hsub ha)) hx,
      localDensity_eq_zero_off _ _ _ hB hx]; ring)]
  have hv := smaller_scale_balanced_variance hsub hA hq hℓ hM hcard hind
  have hb := cube_boundary_volume_le d hN (Nat.cast_nonneg (q*ℓ)) (Nat.cast_le.mpr hqℓ)
  rw [Nat.cast_add] at hv
  exact hv.trans (by linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg α)])

end
end LottTheorems.Simplex
