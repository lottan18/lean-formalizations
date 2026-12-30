import LottTheorems.Simplex.CountTelescope

/-! # From the comparison (9.1) to the power saving
Lott–Magyar–Ponagandla, arXiv:2609.13126v4, §9. Strong induction expresses
the manuscript's least-counterexample argument with `M = N₀ ^ c`.
-/
namespace LottTheorems.Simplex
noncomputable section

/-- The exact induction information available at all strictly smaller positive side lengths. -/
def SmallerScaleBound {K d : ℕ} (Δ : Fin K → Point d) (M c : ℝ) (N : ℕ) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < N → ∀ B : Finset (Point d), B ⊆ box d ℓ → ¬HasSimilarCopy Δ B →
    (B.card:ℝ) ≤ M*(ℓ:ℝ)^((d:ℝ)-c)

/-- The exponent in the normalization of the configuration count in (9.1). -/
def countExponent (K d : ℕ) : ℕ := K*d - 2*(K.choose 2)

/-- Theorem 1.1 follows from the full-box counting lower bound and the analytic comparison
(9.1) at would-be counterexamples. The latter may use the induction hypothesis (9.2)–(9.5). -/
theorem powerSaving_of_count_comparison {K d N₀ : ℕ} (Δ : Fin K → Point d)
    (hN₀ : 1 ≤ N₀) {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (R : ℕ → ℕ)
    (hR : ∀ N > N₀, 0 < R N)
    (hbox : ∀ N > N₀, b*(N:ℝ)^(countExponent K d) ≤ weightedCount Δ N (R N) (fun _ _ ↦ 1))
    (hcompare : ∀ N > N₀, ∀ A : Finset (Point d), A ⊆ box d N → ¬HasSimilarCopy Δ A →
      let α := (A.card:ℝ)/(N:ℝ)^d
      (N₀:ℝ)^c < α*(N:ℝ)^c → SmallerScaleBound Δ ((N₀:ℝ)^c) c N →
      |weightedCount Δ N (R N) (fun _ ↦ indicatorWeight A) -
        α^K * weightedCount Δ N (R N) (fun _ _ ↦ 1)| ≤
        (b/2)*α^K*(N:ℝ)^(countExponent K d)) : PowerSaving Δ := by
  let M := (N₀:ℝ)^c
  have hM : 0 < M := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N₀ by omega)) c
  refine ⟨M, c, hM, hc, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN A hAB hA
    have hpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    by_cases hs : N ≤ N₀
    · have hcard : (A.card:ℝ) ≤ (N:ℝ)^d := by
        exact_mod_cast ((Finset.card_le_card hAB).trans_eq (card_box d N))
      have hpow : (N:ℝ)^c ≤ M := Real.rpow_le_rpow hpos.le (by exact_mod_cast hs) hc.le
      calc
        _ ≤ (N:ℝ)^d := hcard
        _ = (N:ℝ)^c * (N:ℝ)^((d:ℝ)-c) := by
          rw [← Real.rpow_add hpos, show c+((d:ℝ)-c) = d by ring, Real.rpow_natCast]
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hpos.le _)
    · have hlarge := lt_of_not_ge hs
      by_contra! hbad
      let α := (A.card:ℝ)/(N:ℝ)^d
      have hbad' : M/(N:ℝ)^c < α := by
        apply (lt_div_iff₀ (pow_pos hpos d)).mpr
        rw [Real.rpow_sub hpos, Real.rpow_natCast] at hbad
        exact lt_of_eq_of_lt (by ring) hbad
      have hbad'' := (div_lt_iff₀ (Real.rpow_pos_of_pos hpos c)).mp hbad'
      have hα : 0 < α := (div_pos hM (Real.rpow_pos_of_pos hpos c)).trans hbad'
      have hind : SmallerScaleBound Δ M c N := fun ℓ hℓ hlt ↦ ih ℓ hlt hℓ
      have h := hcompare N hlarge A hAB hA hbad'' hind
      rw [weightedCount_eq_zero_of_no_copy Δ N (hR N hlarge) A hA] at h
      have hlow := mul_le_mul_of_nonneg_left (hbox N hlarge) (pow_nonneg hα.le K)
      have hstrict : 0 < b*α^K*(N:ℝ)^(countExponent K d) := by positivity
      change |0 - α^K * weightedCount Δ N (R N) (fun _ _ ↦ 1)| ≤ _ at h
      nlinarith only [(abs_le.mp h).1, hlow, hstrict]

end
end LottTheorems.Simplex
