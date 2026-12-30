import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Embedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact fractional cover by balanced cuts (§6.5)

An edge is its unordered two-element set of vertices. A cut is its set of
crossing edges, so exchanging its two sides gives the same cut. The balanced
cuts are the orbit of a single balanced bipartition under vertex relabeling.
-/

namespace LottTheorems.Simplex
noncomputable section
open Finset

abbrev VertexSet (K : ℕ) := Finset (Fin K)
abbrev CrossingEdges (K : ℕ) := Finset (VertexSet K)

def simplexEdges (K : ℕ) : CrossingEdges K := univ.powersetCard 2

private def smallerSide (K : ℕ) : VertexSet K :=
  univ.map (Fin.castLEEmb (Nat.div_le_self K 2))

/-- Crossing edges of a specified bipartition. -/
def cutEdges {K : ℕ} (S : VertexSet K) : CrossingEdges K :=
  (S ×ˢ Sᶜ).image (fun t => {t.1, t.2})

private theorem card_cutEdges {K : ℕ} (S : VertexSet K) :
    (cutEdges S).card = S.card * (K-S.card) := by
  unfold cutEdges
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_compl, Fintype.card_fin]
  intro x hx y hy h
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hx
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_product.mp hy
  have hx₂' := Finset.mem_compl.mp hx₂
  have hy₂' := Finset.mem_compl.mp hy₂
  change ({x.1,x.2} : VertexSet K) = {y.1,y.2} at h
  have h₁ : x.1 ∈ ({y.1,y.2} : VertexSet K) := by rw [← h]; simp
  have h₂ : x.2 ∈ ({y.1,y.2} : VertexSet K) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  exact Prod.ext (h₁.resolve_right (fun eq => hy₂' (eq ▸ hx₁))) (h₂.resolve_left (fun eq => hx₂' (eq ▸ hy₁)))

private theorem cutEdges_subset {K : ℕ} (S : VertexSet K) : cutEdges S ⊆ simplexEdges K := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hx
  have hn : x.1 ≠ x.2 := fun eq => Finset.mem_compl.mp h₂ (eq ▸ h₁)
  simp [simplexEdges, hn]

private def permuteCut {K : ℕ} (σ : Equiv.Perm (Fin K)) :=
  σ.finsetCongr.finsetCongr

def balancedCuts (K : ℕ) : Finset (CrossingEdges K) :=
  univ.image (fun σ : Equiv.Perm (Fin K) => permuteCut σ (cutEdges (smallerSide K)))

private theorem permuteCut_trans {K} (σ π : Equiv.Perm (Fin K)) (C : CrossingEdges K) :
    permuteCut π (permuteCut σ C) = permuteCut (σ.trans π) C := by
  change (σ.finsetCongr.finsetCongr.trans π.finsetCongr.finsetCongr) C = _
  rw [Equiv.finsetCongr_trans, Equiv.finsetCongr_trans]
  rfl

private theorem permuteCut_mem {K} (σ : Equiv.Perm (Fin K)) {C : CrossingEdges K}
    (hC : C ∈ balancedCuts K) : permuteCut σ C ∈ balancedCuts K := by
  obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hC
  exact Finset.mem_image.mpr ⟨π.trans σ, Finset.mem_univ _, (permuteCut_trans π σ _).symm⟩

theorem balancedCut_card {K : ℕ} {C : CrossingEdges K} (hC : C ∈ balancedCuts K) :
    C.card = (K/2) * (K-K/2) := by
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hC
  simp [permuteCut, Equiv.finsetCongr_apply, card_cutEdges, smallerSide]

theorem balancedCut_subset {K : ℕ} {C : CrossingEdges K} (hC : C ∈ balancedCuts K) :
    C ⊆ simplexEdges K := by
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hC
  intro e he
  obtain ⟨e₀, h₀, rfl⟩ := Finset.mem_map.mp he
  have hcard := (Finset.mem_powersetCard.mp (cutEdges_subset _ h₀)).2
  simpa [simplexEdges, Equiv.finsetCongr_apply, hcard]

/-- Every cut in the orbit has an actual smaller side of size ⌊K/2⌋.
Its crossing edges have one endpoint on each of the two sides. -/
theorem balancedCut_has_sides {K : ℕ} {C : CrossingEdges K} (hC : C ∈ balancedCuts K) :
    ∃ S : VertexSet K, S.card = K/2 ∧ ∀ x ∈ S, ∀ y ∈ Sᶜ, ({x,y} : VertexSet K) ∈ C := by
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hC
  let S := smallerSide K
  refine ⟨σ.finsetCongr S, by simp [Equiv.finsetCongr_apply, S, smallerSide], ?_⟩
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  have hn : σ.symm y ∉ S := by
    intro h
    exact Finset.mem_compl.mp hy (Finset.mem_map.mpr ⟨σ.symm y, h, σ.apply_symm_apply y⟩)
  apply Finset.mem_map.mpr
  refine ⟨{u,σ.symm y}, Finset.mem_image.mpr ⟨(u,σ.symm y),
    Finset.mem_product.mpr ⟨hu, Finset.mem_compl.mpr hn⟩, rfl⟩, ?_⟩
  simp [Equiv.finsetCongr_apply]

private theorem crossing_card_congr {K : ℕ} (e f : VertexSet K)
    (he : e ∈ simplexEdges K) (hf : f ∈ simplexEdges K) :
    ((balancedCuts K).filter fun C => e ∈ C).card =
    ((balancedCuts K).filter fun C => f ∈ C).card := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq e f
    ((Finset.mem_powersetCard.mp he).2.trans (Finset.mem_powersetCard.mp hf).2.symm)
  change σ.finsetCongr e = f at hσ
  subst f
  apply Finset.card_bij (fun C _ => permuteCut σ C)
  · intro C hC
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hC
    exact Finset.mem_filter.mpr ⟨permuteCut_mem σ h₁, Finset.mem_map.mpr ⟨e,h₂,rfl⟩⟩
  · intro C _ D _ h
    exact (permuteCut σ).injective h
  · intro D hD
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hD
    refine ⟨permuteCut σ.symm D, Finset.mem_filter.mpr ⟨permuteCut_mem σ.symm h₁, ?_⟩, ?_⟩
    · exact Finset.mem_map.mpr ⟨σ.finsetCongr e, h₂, σ.finsetCongr.symm_apply_apply e⟩
    · exact (permuteCut σ).apply_symm_apply D

/-- Edge-cut incidence count in the proof of the balanced-cover lemma. -/
theorem balancedCut_incidence {K : ℕ} {e : VertexSet K} (he : e ∈ simplexEdges K) :
    K.choose 2 * ((balancedCuts K).filter fun C => e ∈ C).card =
      (balancedCuts K).card * ((K/2) * (K-K/2)) := by
  let E := simplexEdges K
  let B := balancedCuts K
  have hE : E.card = K.choose 2 := by simp [E, simplexEdges]
  have hdeg (C : CrossingEdges K) (hC : C ∈ B) : (E.filter fun f => f ∈ C) = C := by
    ext f
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨balancedCut_subset hC h,h⟩⟩
  calc
    _ = ∑ f ∈ E, (B.filter fun C => f ∈ C).card := by
      calc
        _ = ∑ _f ∈ E, (B.filter fun C => e ∈ C).card := by simp [hE, B]
        _ = _ := Finset.sum_congr rfl fun f hf => crossing_card_congr e f he hf
    _ = ∑ C ∈ B, (E.filter fun f => f ∈ C).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      calc
        _ = ∑ _C ∈ B, (K/2) * (K-K/2) := Finset.sum_congr rfl fun C hC => by
          rw [hdeg C hC, balancedCut_card hC]
        _ = _ := by simp [B]

theorem balanced_side_product (K : ℕ) : (K/2) * (K-K/2) = K^2/4 := by
  let r := K/2
  have he : K = 2*r ∨ K = 2*r+1 := by dsimp [r]; omega
  rcases he with he | he
  · have hpow : K^2 = (r*r)*4 := by rw [he]; ring
    rw [hpow]
    have hsub : K-K/2 = r := by omega
    rw [hsub, Nat.mul_div_cancel _ (by decide : 0 < 4)]
  · have hpow : K^2 = 4*(r*(r+1)) + 1 := by rw [he]; ring
    rw [hpow, Nat.mul_add_div (by decide : 0 < 4)]
    have hsub : K-K/2 = r+1 := by omega
    simp only [hsub, Nat.reduceDiv, Nat.add_zero, r]

/-- The weight w_K assigned to each unordered balanced cut. -/
def balancedCutWeight (K : ℕ) : ℝ :=
  (K.choose 2 : ℝ) / ((K^2/4 : ℕ) * ((balancedCuts K).card : ℝ))

theorem balancedCutWeight_pos {K : ℕ} (hK : 2 ≤ K) : 0 < balancedCutWeight K := by
  have hL := Nat.choose_pos hK
  have hprod : 0 < K^2/4 := by
    rw [← balanced_side_product]
    exact Nat.mul_pos (by omega) (by omega)
  have hB : 0 < (balancedCuts K).card := Finset.card_pos.mpr
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Equiv.refl (Fin K)))⟩
  unfold balancedCutWeight
  positivity

/-- The moment exponent τ = d|S||T|/(2L) in the arithmetic weight. -/
def balancedCutTau (K d : ℕ) : ℝ :=
  ((d : ℝ) * (K^2/4 : ℕ)) / (2 * (K.choose 2 : ℝ))

theorem balancedCutTau_mul_weight {K : ℕ} (d : ℕ) (hK : 2 ≤ K) :
    balancedCutTau K d * balancedCutWeight K = (d : ℝ)/(2*((balancedCuts K).card : ℝ)) := by
  have hL : (K.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hK).ne'
  have hst : (0 : ℝ) < (K^2/4 : ℕ) := by
    exact_mod_cast (by rw [← balanced_side_product]; exact Nat.mul_pos (by omega) (by omega) :
      0 < K^2/4)
  have hB : 0 < (balancedCuts K).card := Finset.card_pos.mpr
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Equiv.refl (Fin K)))⟩
  have hB' : ((balancedCuts K).card : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  unfold balancedCutTau balancedCutWeight
  field_simp [hL, hst.ne', hB'] <;> ring

/-- Identity (6.8): every edge is covered with total weight exactly one. -/
theorem balancedCut_exact_cover {K : ℕ} (hK : 2 ≤ K) {e : VertexSet K}
    (he : e ∈ simplexEdges K) :
    ∑ _C ∈ (balancedCuts K).filter (fun C => e ∈ C), balancedCutWeight K = 1 := by
  let B := balancedCuts K
  let D := B.filter (fun C => e ∈ C)
  have hinc : K.choose 2 * D.card = B.card * (K^2/4) := by
    simpa [B, D, balanced_side_product] using balancedCut_incidence he
  have hden : (K^2/4 : ℕ) * (B.card : ℝ) ≠ 0 := by
    intro hn
    have hpos := balancedCutWeight_pos hK
    change 0 < (K.choose 2 : ℝ) / ((K^2/4 : ℕ) * (B.card : ℝ)) at hpos
    simp [hn] at hpos
  simp only [Finset.sum_const, nsmul_eq_mul, balancedCutWeight]
  change (D.card : ℝ) * ((K.choose 2 : ℝ) / ((K^2/4 : ℕ) * (B.card : ℝ))) = 1
  rw [← mul_div_assoc, div_eq_one_iff_eq hden, mul_comm (D.card : ℝ), mul_comm (_ : ℝ) (B.card : ℝ)]
  exact_mod_cast hinc

end
end LottTheorems.Simplex
