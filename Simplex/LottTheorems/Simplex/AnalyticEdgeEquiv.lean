import LottTheorems.Simplex.Orthogonality
import LottTheorems.Simplex.BalancedCuts

/-! # Identifying the two vertex-edge descriptions

The distance torus uses pairs i < j. The fractional cover treats edges as
unordered two-element vertex subsets.
-/

namespace LottTheorems.Simplex
open Finset

def orderedToUnorderedEdge {K : ℕ} (e : SimplexEdge K) : ↥(simplexEdges K) :=
  ⟨{e.val.1,e.val.2}, by simp [simplexEdges, e.property.ne]⟩

/-- The two canonical edge descriptions give the same torus up to permutation
of coordinates. -/
noncomputable def orderedEdgeEquiv (K : ℕ) : SimplexEdge K ≃ ↥(simplexEdges K) := by
  apply Equiv.ofBijective orderedToUnorderedEdge
  constructor
  · intro e f h
    have eq : ({e.val.1,e.val.2} : Finset (Fin K)) = {f.val.1,f.val.2} := congrArg Subtype.val h
    have h₁ : e.val.1 ∈ ({f.val.1,f.val.2} : Finset (Fin K)) := eq ▸ mem_insert_self _ _
    have h₂ : e.val.2 ∈ ({f.val.1,f.val.2} : Finset (Fin K)) := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert,mem_singleton] at h₁ h₂
    apply Subtype.ext
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact False.elim (e.property.ne (h₁.trans h₂.symm))
    · exact Prod.ext h₁ h₂
    · exact False.elim ((show e.val.2 < e.val.1 by simpa [h₁,h₂] using f.property).not_gt e.property)
    · exact False.elim (e.property.ne (h₁.trans h₂.symm))
  · intro e
    obtain ⟨i,j,hn,hij⟩ := Finset.card_eq_two.mp ((Finset.mem_powersetCard.mp e.property).2)
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨⟨(i,j),h⟩,Subtype.ext hij.symm⟩
    · exact ⟨⟨(j,i),h⟩,Subtype.ext (by simpa [orderedToUnorderedEdge,Finset.pair_comm] using hij.symm)⟩

/-- An enumeration of the edge torus with precisely L = K choose 2 coordinates. -/
noncomputable def simplexEdgeEnumeration (K : ℕ) : Fin (K.choose 2) ≃ SimplexEdge K :=
  ((Finset.equivFinOfCardEq (s := simplexEdges K) (by simp [simplexEdges])).symm).trans
    (orderedEdgeEquiv K).symm

end LottTheorems.Simplex
