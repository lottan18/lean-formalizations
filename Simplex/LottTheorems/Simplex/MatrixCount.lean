import LottTheorems.Simplex.MatrixBox
import LottTheorems.Simplex.MatrixDyadic

/-! # Integer row-orthogonal matrix pairs, Lemma B.1
The zero-rank contributions are computed directly in the actual integer
matrix box. The nonzero-rank exponent calculation is in MatrixDyadic.
-/
namespace LottTheorems.Simplex
open Finset
noncomputable section

/-- For zero row rank on either side the choice of the other matrix is unrestricted. -/
theorem zeroRank_card_le (s t n R : ℕ) :
    ((orthogonalMatrixPairs s t n R).filter (fun z => z.1 = 0 ∨ z.2 = 0)).card ≤
      (2*R+1)^(n*t) + (2*R+1)^(n*s) := by
  classical
  let Z₁ := ({0} : Finset (Fin s → Fin n → ℤ)).product (integerMatrixBox t n R)
  let Z₂ := (integerMatrixBox s n R).product ({0} : Finset (Fin t → Fin n → ℤ))
  have hsub : (orthogonalMatrixPairs s t n R).filter (fun z => z.1 = 0 ∨ z.2 = 0) ⊆ Z₁ ∪ Z₂ := by
    intro z hz
    obtain ⟨hb,hz0⟩ := mem_filter.mp hz
    have hpair := mem_product.mp (mem_filter.mp hb).1
    rcases hz0 with h | h
    · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr h,hpair.2⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨hpair.1,mem_singleton.mpr h⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans_eq (by simp [Z₁,Z₂]))

/-- The two zero-rank contributions have the exponent of B.1. -/
theorem zeroRank_card_le_matrix_power {s t n R : ℕ} (hR : 1 ≤ R)
    (hs : 2*s ≤ n) (ht : 2*t ≤ n) :
    ((orthogonalMatrixPairs s t n R).filter (fun z => z.1 = 0 ∨ z.2 = 0)).card ≤
      (3^(n*t)+3^(n*s))*R^(n*(s+t)-2*s*t) := by
  have ht' : n*t ≤ n*(s+t)-2*s*t := by
    simpa [Nat.mul_comm] using matrix_rank_exponent_le (a:=0) (b:=t) (Nat.zero_le s) (le_refl t) hs ht
  have hs' : n*s ≤ n*(s+t)-2*s*t := by
    simpa [Nat.mul_comm] using matrix_rank_exponent_le (a:=s) (b:=0) (le_refl s) (Nat.zero_le t) hs ht
  have hstep (e : ℕ) (he : e ≤ n*(s+t)-2*s*t) : (2*R+1)^e ≤ 3^e*R^(n*(s+t)-2*s*t) := by
    calc
      _ ≤ (3*R)^e := Nat.pow_le_pow_left (by omega) e
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR he)
  exact (zeroRank_card_le _ _ _ _).trans ((Nat.add_le_add (hstep _ ht') (hstep _ hs')).trans_eq (add_mul ..).symm)

end
end LottTheorems.Simplex
