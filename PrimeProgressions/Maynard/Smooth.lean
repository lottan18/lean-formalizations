import Progressions.TwinSlice
import PrimeGapsTheory.ArithmeticFunction.LYTransform.Specialized
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Inserting a prime translates one logarithmic coordinate by
log p / log R. The simplex support makes this identity valid across
the product cutoff for the transformed sieve coefficients. -/
open Finset Real PrimeGaps
open scoped ContDiff
noncomputable section
namespace Progressions.Twins.Slice
variable {k N W p : ℕ} {R a : ℝ} {r : Fin k → ℕ} {F : EuclideanSpace ℝ (Fin k) → ℝ}

def profile (R : ℝ) (r : Fin k → ℕ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => log (r i) / log R

lemma profile_support (hs : Function.support F ⊆ 𝓡 k) (hR : 1 < R)
    (hr : ∀ i, r i ≠ 0) (hn : F (profile R r) ≠ 0) :
    ∏ i, r i ≤ ⌊R⌋₊ := by
  have ht := (EuclideanSpace.mem_scaledStdSimplex_iff.mp (hs hn)).2
  change (∑ i, log (r i) / log R) ≤ 1 at ht
  rw [← sum_div,div_le_iff₀ (log_pos hR),one_mul] at ht
  have hh : ∀ i ∈ univ, (r i:ℝ) ≠ 0 := fun i _ => by exact_mod_cast hr i
  have hp : 0 < ∏ i, (r i:ℝ) :=
    prod_pos fun i _ => Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hr i))
  rw [Nat.le_floor_iff (zero_lt_one.trans hR).le,Nat.cast_prod,
    ← Real.log_le_log_iff hp (zero_lt_one.trans hR),Real.log_prod hh]
  exact ht

lemma y_raise (hs : Function.support F ⊆ 𝓡 k) (hR : 1 < R)
    (hp : p.Prime) (hw : ¬ p ∣ W) (i : Fin k)
    (hr : r ∈ away (permissibleSupport k ⌊R⌋₊ W) p) :
    y₀ R W F (raise p i r) = F (profile R (raise p i r)) := by
  obtain ⟨hr,ha⟩ := mem_filter.mp hr
  obtain ⟨_,hc,hq⟩ := mem_permissibleSupport_iff.mp hr
  have hf : Squarefree (∏ j, raise p i r j) := by
    rw [raise_prod]
    exact (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr ha)).mpr ⟨hp.prime.squarefree,hq⟩
  rw [y₀_apply]
  split
  · rfl
  next hn =>
    symm
    by_contra he
    apply hn
    refine mem_permissibleSupport_iff.mpr ⟨profile_support hs hR
      (fun j => prod_ne_zero_iff.mp hf.ne_zero j (mem_univ _)) he,?_,hf⟩
    rw [raise_prod]
    exact (hp.coprime_iff_not_dvd.mpr hw).mul_left hc

lemma raise_dist (hR : 1 < R) (hp : p.Prime) (i : Fin k) (hr : ∀ j, r j ≠ 0) :
    dist (profile R r) (profile R (raise p i r)) = log p / log R := by
  have he : profile R (raise p i r) - profile R r =
      EuclideanSpace.single i (log p / log R) := by
    ext j
    by_cases hij : j = i
    · subst j
      have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hr' : (r i:ℝ) ≠ 0 := by exact_mod_cast hr i
      simp [profile,raise,Real.log_mul hp' hr',add_div]
    simp [profile,raise,hij,Ne.symm hij]
  rw [dist_comm,dist_eq_norm,he,PiLp.norm_single,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (log_nonneg (by exact_mod_cast hp.one_le)) (log_pos hR).le)]


theorem smooth_slice_bound (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hs : Function.support F ⊆ 𝓡 k) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N W p : ℕ}, 2 ≤ N → p.Prime → ¬ p ∣ W → ∀ i : Fin k,
      ∀ r ∈ away (permissibleSupport k ⌊(N:ℝ)^a⌋₊ W) p,
        |slice p i (y₀ ((N:ℝ)^a) W F) r| ≤ C * (log p / log N + 1 / (p:ℝ)) := by
  have hc := HasCompactSupport.of_support_subset_isCompact
    EuclideanSpace.isCompact_scaledStdSimplex hs
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hF.continuous
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hF (by simp)
  let C := 1 + (L:ℝ)/a + (k:ℝ)*B*2
  refine ⟨C,by unfold C; positivity,?_⟩
  intro N W p hn hp hw i r hr
  let R := (N:ℝ)^a
  have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hR : 1 < R := Real.one_lt_rpow hn' ha
  have hr' := (mem_filter.mp hr).1
  have h₁ (j : Fin k) : |y₀ R W F (raise p j r)| ≤ B := by
    rw [y_raise hs hR hp hw j hr,← Real.norm_eq_abs]
    exact hB _
  have h₂ : |y₀ R W F r - y₀ R W F (raise p i r)| ≤ L * (log p / log R) := by
    rw [y_raise hs hR hp hw i hr,y₀_apply,if_pos hr',← Real.dist_eq]
    have ht := hL.dist_le_mul (profile R r) (profile R (raise p i r))
    rw [raise_dist hR hp i (mem_permissibleSupport_iff'.mp hr').1] at ht
    exact ht
  apply (slice_bound hp hb h₁ h₂).trans
  rw [show log R = a*log N from Real.log_rpow (zero_lt_one.trans hn') _,
    show (L:ℝ)*(log p/(a*log N)) = ((L:ℝ)/a)*(log p/log N) by ring,
    show (k:ℝ)*B*2/p = (k:ℝ)*B*2*(1/(p:ℝ)) by ring,mul_add C]
  have hl : 0 ≤ log p / log N := div_nonneg (log_nonneg (by exact_mod_cast hp.one_le)) (log_pos hn').le
  unfold C
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (k:ℝ)*B*2 by positivity]) hl)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

end Progressions.Twins.Slice
