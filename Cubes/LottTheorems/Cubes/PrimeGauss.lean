import LottTheorems.Cubes.UnitSums
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-! # Prime-modulus cubic Gauss sums

For the homogeneous cubic in Lemma 3.1 of arXiv:2611.05267v2, use character
orthogonality on the image of cubing. The index of that image is at most
three, and the trivial Gauss sum cancels the zero residue.
-/

namespace LottTheorems.Cubes
noncomputable section
open Finset
open scoped Classical

local instance {p : ℕ} [Fact p.Prime] (X : Subgroup (MulChar (ZMod p) ℂ)) : Fintype X :=
  Fintype.ofFinite X

/-- Nontrivial Gauss sums for a prime field have absolute value exactly the square root of its order. -/
theorem norm_prime_gaussSum {p : ℕ} [Fact p.Prime]
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ ≠ 1)
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) :
    ‖gaussSum χ ψ‖ = Real.sqrt p := by
  have h := gaussSum_mul_gaussSum_eq_card hχ (AddChar.IsPrimitive.of_ne_one hψ)
  rw [← star_gaussSum_eq] at h
  have hs := congrArg norm h
  simp only [norm_mul, norm_star, Complex.norm_natCast, ZMod.card] at hs
  nlinarith [norm_nonneg (gaussSum χ ψ), Real.sqrt_nonneg p, Real.sq_sqrt (Nat.cast_nonneg p : 0 ≤ (p : ℝ))]

/-- At most three multiplicative characters are trivial on all cubes. -/
theorem card_annihilator_cubeRange_le {p : ℕ} [Fact p.Prime] :
    Nat.card ((MulChar.subgroupOrderIsoSubgroupMulChar (ZMod p) ℂ
      (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range).ofDual) ≤ 3 := by
  rw [MulChar.card_subgroupOrderIsoSubgroupMulChar]
  change (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range.index ≤ 3
  rw [IsCyclic.index_powMonoidHom_range]
  exact Nat.gcd_le_right _ (by decide)

/-- Orthogonality on the subgroup of characters trivial on `H`. -/
theorem sum_annihilator_char {p : ℕ} [Fact p.Prime] (H : Subgroup (ZMod p)ˣ)
    (u : (ZMod p)ˣ) :
    let X := (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod p) ℂ H).ofDual
    ∑ χ : X, χ.val (u : ZMod p) = if u ∈ H then (Nat.card X : ℂ) else 0 := by
  classical
  let X := (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod p) ℂ H).ofDual
  change (∑ χ : X, χ.val (u : ZMod p)) = if u ∈ H then (Nat.card X : ℂ) else 0
  split_ifs with hu
  · have h (χ : X) : χ.val (u : ZMod p) = 1 :=
      (MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff.mp χ.property) u hu
    simp [h, Nat.card_eq_fintype_card]
  · have hsep : ¬(∀ χ ∈ X, χ (u : ZMod p) = 1) := by
      intro h
      apply hu
      have := (MulChar.mem_subgroupOrderIsoSubgroupMulChar_symm_iff
        (X := X) (m := u)).mpr h
      simpa [X] using this
    push Not at hsep
    obtain ⟨η, hη, hηu⟩ := hsep
    let e : X := ⟨η, hη⟩
    refine eq_zero_of_mul_eq_self_left hηu ?_
    rw [mul_sum]
    exact (Equiv.sum_comp (Equiv.mulLeft e) (fun χ : X => χ.val (u : ZMod p)))

/-- After cancellation with the zero residue, only the nontrivial Gauss sums contribute. -/
theorem norm_one_add_sum_gauss_le {p : ℕ} [Fact p.Prime] (X : Subgroup (MulChar (ZMod p) ℂ))
    (hX : Nat.card X ≤ 3) {ψ : AddChar (ZMod p) ℂ} (hψ : ψ ≠ 1) :
    ‖1 + ∑ χ : X, gaussSum χ.val ψ‖ ≤ 2 * Real.sqrt p := by
  classical
  let s := (Finset.univ : Finset X).erase 1
  have hsplit : 1 + ∑ χ : X, gaussSum χ.val ψ = ∑ χ ∈ s, gaussSum χ.val ψ := by
    have h := Finset.sum_erase_add (Finset.univ : Finset X)
      (fun χ : X => gaussSum χ.val ψ) (Finset.mem_univ (1 : X))
    simp only [OneMemClass.coe_one, gaussSum_one_left hψ] at h
    dsimp [s]
    linear_combination -h
  have hc : s.card ≤ 2 := by
    rw [Nat.card_eq_fintype_card] at hX
    simp [s, Finset.card_erase_of_mem]
    omega
  rw [hsplit]
  calc
    _ ≤ ∑ χ ∈ s, ‖gaussSum χ.val ψ‖ := norm_sum_le _ _
    _ = (s.card : ℝ) * Real.sqrt p := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro χ hχ
      exact norm_prime_gaussSum hψ (fun hc => (Finset.mem_erase.mp hχ).1 (Subtype.ext hc))
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.sqrt_nonneg _)

/-- The fibers of a homomorphism have the kernel's cardinality throughout its image. -/
private theorem sum_fiberwise_hom {G : Type*} [CommGroup G] [Fintype G]
    (f : G →* G) (v c : G → ℂ)
    (hin : ∀ y ∈ f.range, c y = Nat.card f.ker)
    (hout : ∀ y ∉ f.range, c y = 0) :
    ∑ u : G, v (f u) = ∑ y : G, c y * v y := by
  classical
  rw [← Fintype.sum_fiberwise' (g := f) (f := v)]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : y ∈ f.range
  · obtain ⟨x, rfl⟩ := hy
    have hcard : Nat.card {z : G // f z = f x} = Nat.card f.ker :=
      Nat.card_congr (f.fiberEquivKer x)
    rw [hin _ ⟨x, rfl⟩, ← hcard, Nat.card_eq_fintype_card]
    simp [nsmul_eq_mul]
  · have : IsEmpty {z : G // f z = y} := ⟨fun z => hy ⟨z.val, z.property⟩⟩
    simp [hout y hy]

private lemma split_zero_units {p : ℕ} [Fact p.Prime] (f : ZMod p → ℂ) :
    ∑ x, f x = f 0 + ∑ u : (ZMod p)ˣ, f (u : ZMod p) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne f 0]
  congr 1
  exact (unitsEquivNeZero.sum_comp (fun v : {x : ZMod p // x ≠ 0} => f v.val)).symm

private theorem sum_unit_hom_gauss {p : ℕ} [Fact p.Prime]
    (f : (ZMod p)ˣ →* (ZMod p)ˣ) (ψ : AddChar (ZMod p) ℂ) :
    let X := (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod p) ℂ f.range).ofDual
    ∑ u : (ZMod p)ˣ, ψ ((f u : (ZMod p)ˣ) : ZMod p) = ∑ χ : X, gaussSum χ.val ψ := by
  classical
  let X := (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod p) ℂ f.range).ofDual
  have hcard : Nat.card X = Nat.card f.ker := by
    rw [show Nat.card X = Nat.card ((ZMod p)ˣ ⧸ f.range) from
      MulChar.card_subgroupOrderIsoSubgroupMulChar]
    exact Subgroup.index_range
  have hsplit (χ : X) :
      ∑ u : (ZMod p)ˣ, χ.val (u : ZMod p) * ψ (u : ZMod p) = gaussSum χ.val ψ := by
    rw [gaussSum, split_zero_units]
    simp only [MulChar.map_zero, zero_mul, zero_add]
  calc
    _ = ∑ u : (ZMod p)ˣ, (∑ χ : X, χ.val (u : ZMod p)) * ψ (u : ZMod p) := by
      apply sum_fiberwise_hom (G := (ZMod p)ˣ) f (fun u => ψ (u : ZMod p))
        (fun u => ∑ χ : X, χ.val (u : ZMod p))
      · intro u hu
        calc
          _ = (Nat.card X : ℂ) := by
            simpa only [if_pos hu] using (sum_annihilator_char (p := p) f.range u)
          _ = _ := congrArg (fun k : ℕ => (k : ℂ)) hcard
      · intro u hu
        simpa only [if_neg hu] using (sum_annihilator_char (p := p) f.range u)
    _ = _ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun χ _ => hsplit χ)

/-- Complete homogeneous cubic sum bound used in Lemma 3.1. -/
theorem norm_sum_cube_prime_le {p : ℕ} [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) :
    ‖∑ x : ZMod p, ZMod.stdAddChar (a * x ^ 3)‖ ≤ 2 * Real.sqrt p := by
  classical
  let f := (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ)
  let X := (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod p) ℂ f.range).ofDual
  let ψ := ZMod.stdAddChar.mulShift a
  have hsum := sum_unit_hom_gauss f ψ
  change ‖∑ x : ZMod p, ψ (x ^ 3)‖ ≤ _
  rw [split_zero_units (fun x : ZMod p => ψ (x ^ 3))]
  simp only [zero_pow (by decide : 3 ≠ 0), AddChar.map_zero_eq_one]
  change ‖1 + ∑ u : (ZMod p)ˣ, ψ ((f u : (ZMod p)ˣ) : ZMod p)‖ ≤ _
  rw [hsum]
  exact norm_one_add_sum_gauss_le X card_annihilator_cubeRange_le (ZMod.isPrimitive_stdAddChar p ha)

/-- Prime-level real lower bound after removing the zero residue. -/
theorem unitCubicMean_prime_lower {p : ℕ} [hp : Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) :
    -(1 + 2 * Real.sqrt p) / (p - 1 : ℝ) ≤ (unitCubicMean a).re := by
  classical
  let W := ∑ x : ZMod p, ZMod.stdAddChar (a * x ^ 3)
  have hW : ‖W‖ ≤ 2 * Real.sqrt p := norm_sum_cube_prime_le a ha
  have hl : -(2 * Real.sqrt p) ≤ W.re := (abs_le.mp ((Complex.abs_re_le_norm W).trans hW)).1
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hu : unitCubicMean a = (W - 1) / ((p : ℝ) - 1 : ℝ) := by
    rw [unitCubicMean, Nat.totient_prime hp.out, Nat.cast_pred hp.out.pos]
    push_cast
    congr 1
    dsimp [W]
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun x : ZMod p => ZMod.stdAddChar (a * x ^ 3)) 0]
    simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, AddChar.map_zero_eq_one, add_sub_cancel_left]
    exact unitsEquivNeZero.sum_comp (fun v : {x : ZMod p // x ≠ 0} => ZMod.stdAddChar (a * v.val ^ 3))
  rw [hu, Complex.div_ofReal_re]
  simp only [Complex.sub_re, Complex.one_re]
  exact (div_le_div_iff_of_pos_right (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith)

end
end LottTheorems.Cubes
