import FunctionFieldBourgain.LLWTheorem
import Mathlib.FieldTheory.Finite.Extension

/-! # Distinct monic irreducible factors over a finite field -/
noncomputable section
namespace FunctionFieldBourgain.LLWProof
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
variable {F : Type*} [Field F] {g l : F[X]}

def factors (g : F[X]) := (normalizedFactors g).toFinset

theorem mem_factors (hg : g ≠ 0) :
    l ∈ factors g ↔ Irreducible l ∧ l.Monic ∧ l ∣ g := by
  rw [factors,Multiset.mem_toFinset,mem_normalizedFactors_iff' hg]
  exact ⟨fun ⟨hi,hm,hd⟩ => ⟨hi,hm ▸ monic_normalize hi.ne_zero,hd⟩,
    fun ⟨hi,hm,hd⟩ => ⟨hi,hm.normalize_eq_self,hd⟩⟩

theorem degree_with_multiplicity (hg : g ≠ 0) :
    ((normalizedFactors g).map natDegree).sum = g.natDegree := by
  have h := prod_normalizedFactors hg
  rw [← natDegree_multiset_prod _ (fun e => (irreducible_of_normalized_factor 0 e).ne_zero rfl)]
  exact le_antisymm (natDegree_le_of_dvd h.dvd hg)
    (natDegree_le_of_dvd h.symm.dvd (h.ne_zero_iff.mpr hg))

theorem degree_sum_le (hg : g ≠ 0) :
    ∑ l ∈ factors g, l.natDegree ≤ g.natDegree := by
  rw [← degree_with_multiplicity hg]
  change ((normalizedFactors g).dedup.map natDegree).sum ≤ _
  have hh := Multiset.map_le_map (f:=natDegree) (Multiset.dedup_le (normalizedFactors g))
  obtain ⟨a,ha⟩ := exists_add_of_le hh
  rw [ha,Multiset.sum_add]
  exact Nat.le_add_right _ _

theorem degree_sum_eq (hg : g ≠ 0) (hs : Squarefree g) :
    ∑ l ∈ factors g, l.natDegree = g.natDegree := by
  change ((normalizedFactors g).dedup.map natDegree).sum = _
  rw [Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hg).mp hs),
    degree_with_multiplicity hg]

theorem factor_card (hg : g ≠ 0) : (factors g).card ≤ g.natDegree := by
  refine le_trans ?_ (degree_sum_le hg)
  simpa using sum_le_sum (s:=factors g) (f:=fun _ => 1)
    (g:=fun l => l.natDegree) (fun _ h => ((mem_factors hg).mp h).1.natDegree_pos)

end FunctionFieldBourgain.LLWProof
