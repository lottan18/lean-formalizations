import LottTheorems.Simplex.MatrixCount
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Summation over the actual row ranks in Lemma B.1
The remaining geometric input is the positive-rank block count, obtained
in the paper from primitive orthogonal lattices, the two-height flag count,
and the number of generating rows in each fixed lattice.
-/
namespace LottTheorems.Simplex
open Finset
noncomputable section

/-- Rational dimension of the span of the integer rows. -/
def integerRowRank {s n : ℕ} (U : Fin s → Fin n → ℤ) : ℕ :=
  (Set.range (fun i j => (U i j : ℚ))).finrank ℚ

theorem integerRowRank_le {s n : ℕ} (U : Fin s → Fin n → ℤ) : integerRowRank U ≤ s := by
  simpa [integerRowRank] using (finrank_range_le_card (R := ℚ) (fun i j => (U i j : ℚ)))

theorem eq_zero_of_integerRowRank_eq_zero {s n : ℕ} (U : Fin s → Fin n → ℤ)
    (h : integerRowRank U = 0) : U = 0 := by
  let v (i : Fin s) (j : Fin n) := (U i j : ℚ)
  have hz : Submodule.span ℚ (Set.range v) = ⊥ := Submodule.finrank_eq_zero.mp h
  funext i j
  have hi := Submodule.subset_span (R := ℚ) (Set.mem_range_self i : v i ∈ Set.range v)
  rw [hz] at hi
  have hi' : v i = 0 := hi
  have hh := congrFun hi' j
  change (U i j : ℚ) = 0 at hh
  change U i j = 0
  exact_mod_cast hh

def matrixRankBlock (s t n R a b : ℕ) :=
  (orthogonalMatrixPairs s t n R).filter (fun z => integerRowRank z.1 = a ∧ integerRowRank z.2 = b)

/-- Final summation in B.1, assuming the bound for positive-rank pairs
with both ranks fixed. The variables in the conclusion count actual
bounded integer matrices satisfying UVᵀ=0. -/
theorem integer_matrix_orthogonality_of_rank_blocks {s t n : ℕ}
    (hs : 2*s ≤ n) (ht : 2*t ≤ n)
    {C : ℝ} (hC : 0 < C)
    (hblock : ∀ R a b : ℕ, 1 ≤ R → 0 < a → a ≤ s → 0 < b → b ≤ t →
      ((matrixRankBlock s t n R a b).card : ℝ) ≤ C*(R:ℝ)^(a*(n-b)+b*(n-a))) :
    ∃ K > (0:ℝ), ∀ R : ℕ, 1 ≤ R →
      ((orthogonalMatrixPairs s t n R).card : ℝ) ≤ K*(R:ℝ)^(n*(s+t)-2*s*t) := by
  classical
  let bins := (Icc 1 s).product (Icc 1 t)
  let E := n*(s+t)-2*s*t
  let K₀ := 3^(n*t)+3^(n*s)
  refine ⟨(K₀:ℝ) + bins.card*C, by dsimp [K₀]; positivity, ?_⟩
  intro R hR
  let P := orthogonalMatrixPairs s t n R
  let Z := P.filter (fun z => z.1 = 0 ∨ z.2 = 0)
  let block (ab : ℕ × ℕ) := matrixRankBlock s t n R ab.1 ab.2
  have cover : P ⊆ Z ∪ bins.biUnion block := by
    intro z hz
    by_cases hzero : z.1 = 0 ∨ z.2 = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,hzero⟩)
    · push Not at hzero
      have h₁ : 1 ≤ integerRowRank z.1 := Nat.one_le_iff_ne_zero.mpr
        (fun h => hzero.1 (eq_zero_of_integerRowRank_eq_zero _ h))
      have h₂ : 1 ≤ integerRowRank z.2 := Nat.one_le_iff_ne_zero.mpr
        (fun h => hzero.2 (eq_zero_of_integerRowRank_eq_zero _ h))
      apply mem_union_right
      exact mem_biUnion.mpr ⟨(integerRowRank z.1, integerRowRank z.2),
        mem_product.mpr ⟨mem_Icc.mpr ⟨h₁,integerRowRank_le _⟩,
          mem_Icc.mpr ⟨h₂,integerRowRank_le _⟩⟩, mem_filter.mpr ⟨hz,rfl,rfl⟩⟩
  have cover' : P.card ≤ Z.card + ∑ ab ∈ bins, (block ab).card := by
    exact (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le) _))
  have hZ : (Z.card : ℝ) ≤ K₀*(R:ℝ)^E := by
    exact_mod_cast zeroRank_card_le_matrix_power hR hs ht
  have hsum : (∑ ab ∈ bins, ((block ab).card : ℝ)) ≤ bins.card * (C*(R:ℝ)^E) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro ab hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
    obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
    exact (hblock R ab.1 ab.2 hR ha₁ ha₂ hb₁ hb₂).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hR)
        (matrix_rank_exponent_le ha₂ hb₂ hs ht)) hC.le)
  calc
    _ ≤ (Z.card:ℝ) + ∑ ab ∈ bins, ((block ab).card : ℝ) := by exact_mod_cast cover'
    _ ≤ K₀*(R:ℝ)^E + bins.card*(C*(R:ℝ)^E) := add_le_add hZ hsum
    _ = _ := by ring

end
end LottTheorems.Simplex
