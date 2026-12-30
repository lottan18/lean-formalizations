/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
import PrimeGapsTheory.Gap246.Sieve.Certificate.Hypothesis
import PrimeGapsTheory.Gap246.Endgame.Mollify
import PrimeGapsTheory.Gap246.Endgame.ThetaBV
import PrimeGapsTheory.Gap246.Endgame.Witness

/- Adapted from Axiom Math's PrimeGapsTheory.Gap246.Endgame.Witness
   (enlarged_S_positive) and PrimeGapsTheory.Gap246.Endgame.Main (thm_dhl).
   We require the error to be below half the fixed positive gap and retain
   the other half times mainScale. The final bound uses the rescaled smooth
   profile and the original sieve sums, before the positivity argument. -/

open Real

open scoped Topology

open Finset MeasureTheory GPYSieveS1 MaynardSmoothY Filter PrimeGaps
open scoped PrimeGaps PrimeGaps.sieveTruncation PrimeGaps.sieveModulus BigOperators

open Gaps246

namespace Progressions.Twins

theorem enlarged_S_margin {k : ℕ} (hk : 2 ≤ k) (h : Fin k → ℕ) (hadm : IsAdmissible h)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFsupp : Function.support F ⊆ enlargedSimplex k ε)
    (θ δ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hθ' : θ < 1 / 2)
    (hLD : Nat.HasLevelOfDistribution Set.univ θ 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (θ / 2))
    (hεθ : 1 + ε < 1 / θ)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hwit : ρ * (∫ x in enlargedSimplex k ε, (F x) ^ 2) < (θ / 2 - δ) * (∑ m, jEps k ε m F)) :
    ∃ b : ℝ, 0 < b ∧ ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) →
      ∀ w₀ : ZMod (W N), (∀ i, ((w₀.val : ℤ) + h i).gcd (W N) = 1) →
        b * PrimeGaps.mainScale k N R (W N) ≤ PrimeGaps.S₂ h (lambdaEps k N δ θ ε F) N w₀ -
            ρ * PrimeGaps.S₁ h (lambdaEps k N δ θ ε F) N w₀ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  set Ienl : ℝ := ∫ x in enlargedSimplex k ε, (F x) ^ 2 with hIenldef
  obtain ⟨q, hqmargin⟩ := exists_fixedWidth_Jsum_margin hk ε hε hε1 F hF hFsupp
      (θ / 2 - δ) ρ Ienl (by simpa [Ienl] using hwit)
  set η : ℝ := (((q + 1 : ℕ) : ℝ))⁻¹ with hηdef
  have hη : 0 < η := by
    rw [hηdef]
    positivity
  set Jsum : ℝ := ∑ m : Fin k, (1 + ε) ^ (k + 1) *
      PrimeGaps.J m (PrimeGaps.retainedProfileLp (ε := ε) (η := η) m (Grescale ε F)
        (Grescale_contDiff hF)
        (support_rescale_subset hε hFsupp)) with hJsumdef
  obtain ⟨C1, hC1, N1, HS1⟩ := prop_s1 hk h hadm ε hε F hF hFsupp θ δ ⟨hθ0, hθ1⟩ hδ hεθ
  have hS2 : ∀ m : Fin k, ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) →
      ∀ w₀ : ZMod (W N), (∀ i, ((w₀.val : ℤ) + h i).gcd (W N) = 1) →
      PrimeGaps.S₂m h (lambdaEps k N δ θ ε F) N w₀ m ≥
        PrimeGaps.profileSecondMomentMainTerm N (R ^ (1 + ε)) (W N) m
            (PrimeGaps.retainedProfileLp (ε := ε) (η := η) m (Grescale ε F)
              (Grescale_contDiff hF) (support_rescale_subset hε hFsupp)) -
          C * PrimeGaps.profileSecondMomentErrorScale N R (W N)
            (MaynardSmoothY.Fmax (Grescale ε F))
            (PrimeGaps.retainedProfile ε η m (Grescale ε F)) :=
    fun m ↦ prop_s2_fixedWidth hk h hadm m ε η hε hη F hF hFsupp
      θ δ ⟨hθ0, hθ1⟩ hθ' hLD hδ hεθ
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  choose C2 hC2 N2 HS2 using hS2
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  set Fm : ℝ := MaynardSmoothY.Fmax (Grescale ε F) with hFmdef
  set c : ℝ := (θ / 2 - δ) * Jsum - ρ * Ienl with hcdef
  have hc : 0 < c := by
    rw [hcdef]
    simpa [Jsum, η, Ienl] using hqmargin
  set E2 : ℝ := ∑ m : Fin k, C2 m *
      (Fm ^ 2 + MaynardSmoothY.Fmax (PrimeGaps.retainedProfile ε η m (Grescale ε F)) ^ 2)
      with hE2def
  set e : ℕ → ℝ := fun N ↦ (E2 + ρ * C1 * Fm ^ 2) / PrimeGaps.D₀ (N : ℝ) with hedef
  have heT : Filter.Tendsto e Filter.atTop (𝓝 0) := by
    rw [hedef]
    exact PrimeGaps.MainProp.tendsto_coeff_div_D0 _
  have hev : ∀ᶠ N : ℕ in Filter.atTop, e N < c / 2 :=
    heT.eventually_lt_const (half_pos hc)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  set N2sup : ℝ := Finset.univ.sup' Finset.univ_nonempty N2 with hN2supdef
  refine ⟨c / 2, half_pos hc, max (max N1 N2sup) (max (rexp (rexp (rexp 2))) (max (M : ℝ) 1)), ?_⟩
  intro N hN w₀ hw₀
  obtain ⟨hNleft, hNright⟩ := max_le_iff.mp hN
  obtain ⟨hN1', hN2'⟩ := max_le_iff.mp hNleft
  obtain ⟨hNexp, hNMr⟩ := max_le_iff.mp hNright
  obtain ⟨hNM, hN1R⟩ := max_le_iff.mp hNMr
  have hN1 : 1 ≤ N := by exact_mod_cast hN1R
  have hNexp1 : (1 : ℝ) < rexp (rexp (rexp 2)) := by
    have hle := Real.add_one_le_exp (rexp (rexp 2))
    have := Real.exp_pos (rexp 2); linarith
  have hNgt1 : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le hNexp1 hNexp
  have hNposR : (0 : ℝ) < (N : ℝ) := lt_trans one_pos hNgt1
  have hWpos : (0 : ℝ) < (W N : ℝ) := by exact_mod_cast PrimeGaps.W_pos
  have hφWpos : (0 : ℝ) < ((W N).totient : ℝ) := PrimeGaps.totient_W_pos
  have hlogNpos : (0 : ℝ) < Real.log N := Real.log_pos hNgt1
  have hlogNne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hlogNpos
  have hD2 : (2 : ℝ) ≤ PrimeGaps.D₀ (N : ℝ) := PrimeGaps.MaynardOffDiagonal.two_le_D0_of_large hNexp
  have hD0pos : (0 : ℝ) < PrimeGaps.D₀ (N : ℝ) := by linarith
  have hlogR : Real.log R = (θ / 2 - δ) * Real.log N := Real.log_rpow hNposR _
  have hlogRpos : 0 < Real.log R := by
    rw [hlogR]
    exact mul_pos (by linarith [hδ.2]) hlogNpos
  set sc : ℝ := PrimeGaps.mainScale k N R (W N) with hscdef
  have hscpos : 0 < sc := by rw [hscdef, PrimeGaps.mainScale]; positivity
  have hV0 : GPYSieveS1.V0Valid h (W N) w₀.val :=
    ⟨ZMod.val_lt w₀, fun i ↦ Int.isCoprime_iff_gcd_eq_one.mpr (hw₀ i)⟩
  have hHS1 := HS1 N hN1' w₀.val hV0
  have herrbase (m : Fin k) : PrimeGaps.profileSecondMomentErrorScale N R (W N) Fm
        (PrimeGaps.retainedProfile ε η m (Grescale ε F)) =
        (Fm ^ 2 + MaynardSmoothY.Fmax (PrimeGaps.retainedProfile ε η m (Grescale ε F)) ^ 2) *
          sc / PrimeGaps.D₀ (N : ℝ) := by
    rw [hscdef, PrimeGaps.mainScale, PrimeGaps.profileSecondMomentErrorScale]
    field_simp
  have hsumMain : (∑ m, PrimeGaps.profileSecondMomentMainTerm N (R ^ (1 + ε)) (W N) m
        (PrimeGaps.retainedProfileLp (ε := ε) (η := η) m (Grescale ε F)
          (Grescale_contDiff hF) (support_rescale_subset hε hFsupp))) =
          sc * (θ / 2 - δ) * Jsum := by
    have h1 : (∑ m, PrimeGaps.profileSecondMomentMainTerm N (R ^ (1 + ε)) (W N) m
          (PrimeGaps.retainedProfileLp (ε := ε) (η := η) m (Grescale ε F)
            (Grescale_contDiff hF) (support_rescale_subset hε hFsupp))) =
        (((W N).totient : ℝ) ^ k * (N : ℝ) * Real.log (R ^ (1 + ε)) ^ (k + 1) /
            ((W N : ℝ) ^ (k + 1) * Real.log N)) *
          ∑ m, PrimeGaps.J m (PrimeGaps.retainedProfileLp (ε := ε) (η := η) m (Grescale ε F)
            (Grescale_contDiff hF) (support_rescale_subset hε hFsupp)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl
        (fun m _ ↦ by rw [PrimeGaps.profileSecondMomentMainTerm])
    have hJsumfactor : Jsum = (1 + ε) ^ (k + 1) *
        ∑ m, PrimeGaps.J m (PrimeGaps.retainedProfileLp (ε := ε) (η := η) m
          (Grescale ε F) (Grescale_contDiff hF)
          (support_rescale_subset hε hFsupp)) := by
      rw [hJsumdef, Finset.mul_sum]
    rw [h1, Real.log_rpow (by positivity), mul_pow, hJsumfactor, hscdef, PrimeGaps.mainScale, hlogR]
    field_simp
    ring
  have hS2ge : sc * (θ / 2 - δ) * Jsum - E2 * sc / PrimeGaps.D₀ (N : ℝ) ≤
      PrimeGaps.S₂ h (lambdaEps k N δ θ ε F) N w₀ := by
    rw [← PrimeGaps.sum_S₂m_eq_S₂]
    have hle : ∀ m ∈ (Finset.univ : Finset (Fin k)),
        PrimeGaps.profileSecondMomentMainTerm N (R ^ (1 + ε)) (W N) m
            (PrimeGaps.retainedProfileLp (ε := ε) (η := η) m (Grescale ε F)
              (Grescale_contDiff hF) (support_rescale_subset hε hFsupp)) -
          C2 m * PrimeGaps.profileSecondMomentErrorScale N R (W N)
            (MaynardSmoothY.Fmax (Grescale ε F))
            (PrimeGaps.retainedProfile ε η m (Grescale ε F)) ≤
          PrimeGaps.S₂m h (lambdaEps k N δ θ ε F) N w₀ m := by
      exact fun m _ ↦ HS2 m N (le_trans (Finset.le_sup' N2 (Finset.mem_univ m)) hN2') w₀ hw₀
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hle)
    rw [Finset.sum_sub_distrib, hsumMain, ← hFmdef]
    simp_rw [herrbase]
    rw [hE2def, Finset.sum_mul, Finset.sum_div]
    apply congrArg (fun x ↦ sc * (θ / 2 - δ) * Jsum - x)
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hS1up : PrimeGaps.S₁ h (lambdaEps k N δ θ ε F) N w₀ ≤
      sc * Ienl + C1 * Fm ^ 2 * sc / PrimeGaps.D₀ (N : ℝ) := by
    rw [PrimeGaps.MainProp.S1_eq_gpy h (lambdaEps k N δ θ ε F) N w₀]
    have hgpy : GPYSieveS1.S1 h (lambdaEps k N δ θ ε F) (N : ℝ) (W N) w₀.val ≤
        sc * Ienl + C1 * Fm ^ 2 * sc / PrimeGaps.D₀ (N : ℝ) := by
      have h2 := (abs_le.mp hHS1).2
      have hmain_eq : ((W N).totient : ℝ) ^ k * (N : ℝ) * Real.log R ^ k /
          (W N : ℝ) ^ (k + 1) * Ienl = sc * Ienl := by
        rw [hscdef, PrimeGaps.mainScale]
      have herr_eq : C1 * Fm ^ 2 * ((W N).totient : ℝ) ^ k * (N : ℝ) * Real.log R ^ k /
          ((W N : ℝ) ^ (k + 1) * PrimeGaps.D₀ (N : ℝ)) =
          C1 * Fm ^ 2 * sc / PrimeGaps.D₀ (N : ℝ) := by
        rw [hscdef, PrimeGaps.mainScale]
        ring
      linarith [h2, hmain_eq, herr_eq]
    exact hgpy
  have hkey : sc * (c - e N) ≤ PrimeGaps.S₂ h (lambdaEps k N δ θ ε F) N w₀ -
        ρ * PrimeGaps.S₁ h (lambdaEps k N δ θ ε F) N w₀ := by
    have hexp : sc * (c - e N) = (sc * (θ / 2 - δ) * Jsum - E2 * sc / PrimeGaps.D₀ (N : ℝ)) -
          ρ * (sc * Ienl + C1 * Fm ^ 2 * sc / PrimeGaps.D₀ (N : ℝ)) := by
      rw [hcdef, hedef]; field_simp; ring
    rw [hexp]
    have hρ' := mul_le_mul_of_nonneg_left hS1up hρ.le
    linarith [hS2ge, hρ']
  have heN : e N < c / 2 := hM N (by exact_mod_cast hNM)
  refine le_trans ?_ hkey
  rw [mul_comm (c / 2)]
  exact mul_le_mul_of_nonneg_left (by linarith only [heN]) hscpos.le

private theorem scale_identity (k N M : ℕ) (δ θ b : ℝ) (hN : 1 ≤ N) :
    b * (θ / 2 - δ) ^ k *
      ((N : ℝ) / M * ((M.totient : ℝ) / M * Real.log N) ^ k) =
    b * ((M.totient : ℝ) ^ k * (N : ℝ) * Real.log R ^ k / (M : ℝ) ^ (k + 1)) := by
  rw [Gaps246.log_sieveTruncation N hN, mul_pow, div_pow, mul_pow, pow_succ]
  ring

theorem margin50 (hBV : BombieriVinogradov) (hCert : PrimeGaps.ExistsEpsCert 50)
    (h : Fin 50 → ℕ) (hadm : GPYSieveS1.IsAdmissible h) :
    ∃ (a c : ℝ) (F : EuclideanSpace ℝ (Fin 50) → ℝ),
      0 < a ∧ a < 1/2 ∧ 0 < c ∧ ContDiff ℝ (⊤ : ℕ∞) F ∧ Function.support F ⊆ 𝓡 50 ∧
      ∀ᶠ N : ℕ in atTop, ∀ v : ZMod (sieveModulus N),
        (∀ i, ((v.val : ℤ) + h i).gcd (sieveModulus N) = 1) →
        let lam := PrimeGaps.l₀ ((N : ℝ) ^ a) (sieveModulus N) F
        c * ((N : ℝ) / sieveModulus N *
           (((sieveModulus N).totient : ℝ) / sieveModulus N * Real.log N) ^ 50) ≤
          PrimeGaps.S₂ h lam N v - 1 * PrimeGaps.S₁ h lam N v := by
  obtain @⟨ε, hε0, hε1, ct⟩ := hCert
  have hεR : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε0
  have hε1R : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1
  let Q := PrimeGaps.gaps246CertificateRayleigh hε0 hε1 ct
  have hQ : 4 < Q := PrimeGaps.gaps246CertificateRayleigh_gt_four hε0 hε1 ct
  obtain ⟨θ, hθhalf, hθthr, hθε, hLDθ⟩ := lem_theta_bv hBV (ε : ℝ) Q hεR hε1R hQ
  have hθ0 : 0 < θ := one_div_pos.mp
    (lt_trans (by linarith : (0 : ℝ) < 1 + (ε : ℝ)) hθε)
  have hθIoo : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ0, by linarith⟩
  obtain ⟨F, hF, hFsupp, δ, hδ, _, hwit⟩ := lem_mollify hε0 hε1 ct θ hθthr hθε
  obtain ⟨b, hb, N₀, HS⟩ := enlarged_S_margin (by norm_num) h hadm (ε : ℝ) hεR hε1R F hF
    hFsupp θ δ hθIoo hθhalf hLDθ hδ hθε 1 one_pos (by simpa using hwit)
  obtain ⟨hΘ, hΔ⟩ := aux_params_mem hεR hθIoo hδ hθε
  let a := auxTheta δ θ ε / 2 - auxDelta δ θ ε
  refine ⟨a, b * (θ / 2 - δ) ^ 50, Grescale ε F, sub_pos.mpr hΔ.2, ?_,
    mul_pos hb (pow_pos (sub_pos.mpr hδ.2) _), Grescale_contDiff hF,
    support_rescale_subset hεR hFsupp, ?_⟩
  · dsimp [a]
    linarith only [hΘ.2, hΔ.1]
  filter_upwards [eventually_ge_atTop ⌈N₀⌉₊, eventually_ge_atTop 1] with N hN hN1
  intro v hv
  have hN0 : N₀ ≤ (N : ℝ) := (Nat.le_ceil N₀).trans (by exact_mod_cast hN)
  have hs := HS N hN0 v hv
  rw [lambdaEps_eq_l₀_aux F hN1 hεR] at hs
  rw [scale_identity 50 N (sieveModulus N) δ θ b hN1]
  exact hs

end Progressions.Twins
