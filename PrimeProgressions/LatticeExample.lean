import Progressions.PrimeLattice

/-! A nonlinear example. In a dense subset of the two-dimensional
prime box one can take three points x, x+(t,t), x+(t²,t²). -/
open Filter Polynomial Progressions
noncomputable section
namespace LatticeExample

def P (j : Fin 3) : Polynomial ℤ :=
  if j = 0 then 0 else if j = 1 then X else X^2

theorem diagonal :
    ∃ L : ℕ, 0 < L ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset (Vec 2), A ⊆ primeBox 2 n → δ * (primeBox 2 n).card ≤ A.card →
    ∃ x : Vec 2, ∃ t : ℕ, 0 < t ∧ (t:ℝ) < Real.log n ^ L ∧
      x ∈ A ∧ (fun i => x i + t) ∈ A ∧ (fun i => x i + t^2) ∈ A := by
  have hz : ∀ j, (P j).eval 0 = 0 := by
    intro j
    unfold P
    split_ifs <;> simp
  obtain ⟨L,hL,h⟩ := Lattice.theorem_1 2 (by decide) 2 P (fun _ _ => 1) hz
    (fun _ _ _ _ _ => rfl)
  refine ⟨L,hL,fun δ hδ => ?_⟩
  filter_upwards [h δ hδ] with n hn
  intro A hs ha
  obtain ⟨x,t,⟨_,ht,hm⟩,hy⟩ := hn A hs ha
  obtain ⟨a,ha,he⟩ := hm 0
  obtain ⟨b,hb,hb'⟩ := hm 1
  obtain ⟨c,hc,hc'⟩ := hm 2
  refine ⟨x,t,ht,hy,?_,?_,?_⟩
  · convert ha using 1
    funext i
    simpa [vectorFamily,P] using (he i).symm
  · convert hb using 1
    funext i
    apply Int.ofNat_inj.mp
    simpa [vectorFamily,P] using (hb' i).symm
  · convert hc using 1
    funext i
    apply Int.ofNat_inj.mp
    simpa [vectorFamily,P] using (hc' i).symm

#print axioms diagonal
end LatticeExample
