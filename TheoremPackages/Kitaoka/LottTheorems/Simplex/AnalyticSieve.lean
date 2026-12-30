import LottTheorems.Simplex.AnalyticKernel
import LottTheorems.Simplex.AnalyticArc
import LottTheorems.Simplex.CutHS
import OAI.NumberTheory.Ostmann.Preliminaries.SeparatedAdditiveSieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The analytic large sieve on blocks

Lott, Magyar and Ponagandla, arXiv:2609.13126v4, proof of Lemma 4.2 in §7.2.
-/

namespace LottTheorems.Simplex
open Finset CircleMethod

private theorem halfPhase_doubled (t : ℝ) :
    OAI.Ostmann.sieveHalfPhase (2*t) = stdExp t := by
  rw [OAI.Ostmann.sieveHalfPhase, stdExp_def]
  congr 1
  push_cast
  ring

/-- The sharp additive large sieve on a block, with separation 7/(8q).
Indices `row i` are the zero-based representatives of the rows in the block. -/
theorem edge_block_energy {P q : ℕ} {a : ℤ} {ξ : ℝ}
    (hq : 8 ≤ q) (hcop : IsCoprime a (q : ℤ)) (hξ : Real.distInt (ξ - (a : ℝ)/q) ≤ 1/(q : ℝ)^2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (row : ι → Fin P) (hinj : Function.Injective row)
    (hd : ∀ i j, ((row i).val - (row j).val : ℤ).natAbs ≤ q/8) (f : Fin P → ℂ) :
    ∑ i, ‖(oneEdgeKernel P ξ).mulVec f (row i)‖^2 ≤
      ((P : ℝ) + 8*q/7) * ∑ j, ‖f j‖^2 := by
  let x (i : ι) : ℝ := ξ * (((row i).val : ℝ)+1)
  have sep : OAI.Ostmann.CircleSeparated x (7/(8*(q : ℝ))) := by
    intro i j hne m
    have ne : ((row i).val : ℤ) ≠ (row j).val := by
      intro heq
      apply hne
      apply hinj
      exact Fin.ext (by exact_mod_cast heq)
    have hh := edge_block_separated hq hcop hξ ne (hd i j) m
    simpa only [x, mul_add, mul_one, add_sub_add_right_eq_sub, Int.cast_natCast] using hh
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hs := OAI.Ostmann.separated_additive_sieve x (7/(8*(q : ℝ))) (by positivity) sep P 1 f
  have ph (i : ι) (j : Fin P) :
      OAI.Ostmann.sieveHalfPhase (2 * (1 + (j.val : ℝ)) * x i) = oneEdgeKernel P ξ (row i) j := by
    rw [mul_assoc, halfPhase_doubled]
    unfold oneEdgeKernel x
    congr 1
    ring
  simp only [ph, one_div_div, mul_comm (f _) _] at hs
  simpa only [Matrix.mulVec, dotProduct] using hs

/-- The squared one-edge norm bound before dividing by P², in the rational
approximation range of the proof of Lemma 4.2. -/
theorem edge_energy_le {P q : ℕ} {a : ℤ} {ξ : ℝ}
    (hq : 8 ≤ q) (hcop : IsCoprime a (q : ℤ)) (hξ : Real.distInt (ξ - (a : ℝ)/q) ≤ 1/(q : ℝ)^2)
    (f : Fin P → ℂ) :
    ∑ i, ‖(oneEdgeKernel P ξ).mulVec f i‖^2 ≤
      (8*(P : ℝ)/q + 1) * ((P : ℝ)+8*q/7) * ∑ j, ‖f j‖^2 := by
  classical
  -- A block of ⌊q/8⌋+1 consecutive integers has diameter ⌊q/8⌋.
  let b := q / 8 + 1
  have hb : 0 < b := by dsimp [b]; omega
  let M := P/b + 1
  let g (i : Fin P) : Fin M := ⟨i.val/b, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩
  let E := ∑ j, ‖f j‖^2
  let F (i : Fin P) := ‖(oneEdgeKernel P ξ).mulVec f i‖^2
  have heach (t : Fin M) : ∑ i : {i // g i = t}, F i ≤ ((P : ℝ)+8*q/7)*E := by
    apply edge_block_energy hq hcop hξ Subtype.val Subtype.val_injective
    intro i j
    have hi : i.val.val/b = t.val := Fin.mk.inj_iff.mp i.property
    have hj : j.val.val/b = t.val := Fin.mk.inj_iff.mp j.property
    have hi1 := Nat.div_mul_le_self i.val.val b
    have hj1 := Nat.div_mul_le_self j.val.val b
    have hi2 := Nat.lt_div_mul_add (a := i.val.val) hb
    have hj2 := Nat.lt_div_mul_add (a := j.val.val) hb
    rw [hi] at hi1 hi2
    rw [hj] at hj1 hj2
    change ((i.val.val : ℤ)-(j.val.val : ℤ)).natAbs ≤ q/8
    dsimp [b] at *
    omega
  have hqpos : (0 : ℝ) < q := by positivity
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hq8 : (q : ℝ) ≤ 8*(b : ℝ) := by exact_mod_cast (show q ≤ 8*b by dsimp [b]; omega)
  have hM : (M : ℝ) ≤ 8*(P : ℝ)/q+1 := by
    have hdiv : ((P/b : ℕ) : ℝ) * (b : ℝ) ≤ P := by exact_mod_cast Nat.div_mul_le_self P b
    have h' : ((P/b : ℕ) : ℝ) ≤ 8*(P : ℝ)/q := by
      apply (le_div_iff₀ hqpos).mpr
      nlinarith [mul_le_mul_of_nonneg_left hq8 (Nat.cast_nonneg (P/b))]
    simpa [M] using add_le_add_right h' 1
  calc
    ∑ i, F i = ∑ t : Fin M, ∑ i : {i // g i = t}, F i := (Fintype.sum_fiberwise g F).symm
    _ ≤ ∑ _t : Fin M, ((P : ℝ)+8*q/7)*E := sum_le_sum fun t _ ↦ heach t
    _ = (M : ℝ) * (((P : ℝ)+8*q/7)*E) := by simp
    _ ≤ (8*(P : ℝ)/q + 1) * (((P : ℝ)+8*q/7)*E) :=
      mul_le_mul_of_nonneg_right hM (by dsimp [E]; positivity)
    _ = _ := by ring

/-- The estimate for the normalized one-dimensional cut norm in the final line
of §7.2. The explicit constant 20 is independent of P, H and the frequency. -/
theorem oneEdgeKernel_sq_le {P q : ℕ} {a : ℤ} {ξ H : ℝ}
    (hP : 0 < P) (hH : 1 ≤ H) (hHP : H ≤ (P : ℝ)) (hHq : H < (q : ℝ))
    (hqP : (q : ℝ) ≤ (P : ℝ)^2/H) (hcop : IsCoprime a (q : ℤ))
    (hξ : Real.distInt (ξ - (a : ℝ)/q) ≤ 1/(q : ℝ)^2) :
    (cutOpNorm (oneEdgeKernel P ξ) / P)^2 ≤ 20/H := by
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hHpos : 0 < H := by linarith
  by_cases hq : 8 ≤ q
  swap
  · have hunit : cutOpNorm (oneEdgeKernel P ξ)^2 ≤ (P:ℝ)^2 := by
      simpa [oneEdgeKernel,norm_stdExp,sq] using cutOpNorm_sq_le_sum_entries (oneEdgeKernel P ξ)
    have hsmall : H < 8 := hHq.trans (by exact_mod_cast (by omega : q < 8))
    calc
      _ = cutOpNorm (oneEdgeKernel P ξ)^2 / (P:ℝ)^2 := div_pow _ _ _
      _ ≤ 1 := (div_le_one (sq_pos_of_pos hPpos)).mpr hunit
      _ ≤ 8/H := (one_le_div hHpos).mpr hsmall.le
      _ ≤ 20/H := div_le_div_of_nonneg_right (by norm_num) hHpos.le
  have hqpos : (0 : ℝ) < q := by positivity
  let A := (8*(P : ℝ)/q+1)*((P : ℝ)+8*q/7)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hn : cutOpNorm (oneEdgeKernel P ξ) ≤ Real.sqrt A := by
    apply cutOpNorm_le _ (Real.sqrt_nonneg _)
    intro f
    apply (sq_le_sq₀ (cutL2_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (cutL2_nonneg _))).1
    rw [mul_pow, Real.sq_sqrt hA, cutL2_sq, cutL2_sq]
    exact edge_energy_le hq hcop hξ f
  have hsq := (sq_le_sq₀ (cutOpNorm_nonneg _) (Real.sqrt_nonneg _)).2 hn
  rw [Real.sq_sqrt hA] at hsq
  have hpScale : (P : ℝ) ≤ (P : ℝ)^2/H := (le_div_iff₀ hHpos).2 (by nlinarith)
  have hrScale : (P : ℝ)^2 / q ≤ (P : ℝ)^2/H :=
    div_le_div_of_nonneg_left (sq_nonneg _) hHpos hHq.le
  have halg : A = 8*((P : ℝ)^2/q) + (71:ℝ)/7*P + 8*q/7 := by dsimp [A]; field_simp; ring
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hPpos) hHpos]
  have hfin : cutOpNorm (oneEdgeKernel P ξ)^2 ≤ 20*((P : ℝ)^2/H) := by
    rw [halg] at hsq
    linarith
  have hmul := mul_le_mul_of_nonneg_right hfin hHpos.le
  field_simp at hmul ⊢
  linarith

/-- Lemma 4.2 with parameter H and the joint major arc complement. Specializing
H = (Q/2)^(1/L) gives the paper's Q^(-1/L) saving. -/
theorem minorArc_edge_cancellation {L P : ℕ} (β : Fin L → ℝ) {Q R H : ℝ}
    (hL : 0 < L) (hR : 1 ≤ R) (hRP : R ≤ (P : ℝ)) (hH : 1 ≤ H)
    (hHP : H ≤ (P : ℝ)) (hQ : 2*H^L ≤ Q) (hminor : ¬ JointMajorArc Q R β) :
    ∃ e, (cutOpNorm (oneEdgeKernel P (-2*β e)) / P)^2 ≤ 20/H := by
  obtain ⟨e, r, hlo, hhi, happ⟩ := exists_large_edge_denominator β hL hR hRP
    (by linarith) hHP hQ hminor
  apply Exists.intro e
  apply oneEdgeKernel_sq_le (q := r.den) (a := r.num)
    (Nat.cast_pos.mp (by linarith : (0 : ℝ) < P)) hH hHP hlo hhi
  · exact Int.isCoprime_iff_nat_coprime.mpr (Int.natAbs_natCast r.den ▸ r.reduced)
  · apply (Real.distInt_le_abs_sub_int _ 0).trans
    simpa only [Rat.cast_def,Int.cast_zero,sub_zero] using happ

/-- Lemma 4.2 at the scale Q in the paper. The comparison constant 40 is
absolute. The one-edge matrix acts on counting-measure ℓ²([P]). -/
theorem minorArc_exists_small_cut {L P : ℕ} (β : Fin L → ℝ) {Q R : ℝ}
    (hL : 0 < L) (hQ : 2 ≤ Q) (hQR : Q ≤ R) (hRP : R ≤ (P : ℝ))
    (hminor : ¬ JointMajorArc Q R β) :
    ∃ e, (cutOpNorm (oneEdgeKernel P (-2*β e)) / P)^2 ≤ 40 * Q^(-(1/(L : ℝ))) := by
  have lpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have lge : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hQpos : 0 < Q := by linarith
  let s : ℝ := 1/(L : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := (div_le_one lpos).mpr lge
  let H := (Q/2)^s
  have hHalf : 1 ≤ Q/2 := by linarith
  have hH : 1 ≤ H := Real.one_le_rpow hHalf hs.le
  have hHle : H ≤ Q/2 := calc
    _ ≤ (Q/2)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hHalf hs1
    _ = _ := Real.rpow_one _
  have hHpow : H^L = Q/2 := by
    dsimp [H, s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel lpos.ne', Real.rpow_one]
  obtain ⟨e, he⟩ := minorArc_edge_cancellation β hL (by linarith) hRP hH
    (by linarith) (by rw [hHpow]; linarith) hminor
  refine ⟨e, he.trans ?_⟩
  have htwo : (2 : ℝ)^s ≤ 2 := calc
    _ ≤ (2 : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hs1
    _ = _ := Real.rpow_one _
  change 20 / (Q/2)^s ≤ 40 * Q^(-s)
  rw [Real.div_rpow hQpos.le (by norm_num), Real.rpow_neg hQpos.le, div_div_eq_mul_div, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hQpos.le _)
  linarith

end LottTheorems.Simplex
