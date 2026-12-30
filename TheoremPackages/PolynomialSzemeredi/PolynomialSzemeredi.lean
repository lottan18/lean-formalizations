import Progressions.PSZBox

/-! # Bergelson–Leibman and Szemerédi -/

open Finset Filter MeasureTheory Polynomial
noncomputable section
namespace Progressions.Named

/-! ## Polynomial recurrence -/

/-- Polynomial van der Waerden. A common finite set of base points and steps works
for every colouring of the ring with the given finite palette. -/
theorem polynomial_van_der_waerden {R : Type} [CommRing R]
    (s : Finset R[X]) (hs : ∀ p ∈ s, p.eval 0 = 0) (C : Type) [Fintype C] :
    ∃ (B : Finset R) (T : Finset ℕ), ∀ χ : R → C,
      ∃ x ∈ B, ∃ n ∈ T, 0 < n ∧ ∀ p ∈ s, χ (x + p.eval (n : R)) = χ x :=
  PSZ.Color.vdW s hs C

/-- Bergelson–Leibman polynomial multiple recurrence, in positive lower mean.
The action is by the additive group of a ring free of finite rank over ℤ.
Adjoining the zero polynomial includes the original event in the intersection. -/
theorem polynomial_multiple_recurrence {Ω R ι : Type}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [CommRing R] [Countable R] [Module.Finite ℤ R] [Module.Free ℤ R] [Fintype ι]
    (S : PSZ.System R μ) {E : Set Ω} (hE : MeasurableSet E) (hμ : 0 < μ.real E)
    (P : ι → R[X]) (hp : ∀ i, (P i).eval 0 = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c ≤ (∑ n ∈ Icc 1 N,
        μ.real (E ∩ ⋂ i, S.move ((P i).eval (n : R)) ⁻¹' E)) / N := by
  let Q : Option ι → R[X] := fun i => Option.elim i 0 P
  have hQ (i) : (Q i).eval 0 = 0 := by cases i <;> simp [Q, hp]
  obtain ⟨c,hc,K,hK⟩ := S.recurrence.2 E hE hμ _ Q hQ
  have hit (n : ℕ) :
      S.hit E (fun i => (Q i).eval (n : R)) = E ∩ ⋂ i, S.move ((P i).eval (n : R)) ⁻¹' E := by
    ext x
    simp only [PSZ.System.hit, Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨by simpa [Q,S.zero] using h none, fun i => h (some i)⟩
    · rintro ⟨hx,h⟩ (_|i)
      · simpa [Q,S.zero] using hx
      · exact h i
  refine ⟨c,hc,eventually_atTop.2 ⟨K,fun N hN => ?_⟩⟩
  simpa only [hit] using hK N hN

/-- The finite coefficient grid used to obtain a count uniform in the dilation. -/
theorem coefficient_grid {d D k : ℕ} (c : Fin k → PrimeLattice.GridIndex d D)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ PrimeLattice.PolynomialGridRecurrence m ρ c :=
  PSZ.polynomial_grid d D k c ρ hρ

/-- Varnavides averaging for the rescaled family P(Wy)/W. Both the lower bound
and the threshold for M are uniform in W, the modulus N, and the function g. -/
theorem uniform_polynomial_count {d k : ℕ} (P : Family d k) (hp : Vanishes P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop, ∀ W N : ℕ, ∀ [NeZero N], 0 < W →
      ∀ g : Box d N → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) → δ ≤ mass g → c ≤ avg P W M g :=
  theorem_E hp δ hδ

/-- Multidimensional polynomial Szemerédi in integer boxes. The base belongs to A.
The bound M for the positive step is independent of the side length. -/
theorem polynomial_szemeredi {d k : ℕ} (P : Fin k → Fin d → ℤ[X])
    (hp : ∀ j i, (P j i).eval 0 = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, ∀ A : Finset (Fin d → ℕ),
      (∀ z ∈ A, ∀ i, z i ≤ N) → δ * (N : ℝ)^d ≤ A.card →
      ∃ x ∈ A, (∀ i, 0 < x i) ∧ ∃ t : ℕ, 0 < t ∧ t ≤ M ∧
        ∀ j, ∃ z ∈ A, ∀ i, (z i : ℤ) = x i + (P j i).eval (t : ℤ) := by
  let Q : Family d (k+1) := Fin.cons (α := fun _ => Fin d → ℤ[X]) 0 P
  have hQ : Vanishes Q := by
    intro j
    cases j using Fin.cases <;> simp [Q,hp]
  obtain ⟨M,hM,h⟩ := PSZ.polynomial_szemeredi Q hQ hδ
  refine ⟨M,hM,?_⟩
  filter_upwards [h] with N hN
  intro A ha hm
  obtain ⟨x,t,⟨hx,ht,hz⟩,ht'⟩ := hN A ha hm
  obtain ⟨z,ha',he⟩ := hz 0
  have he' : z = x := by ext i; simpa [Q] using he i
  exact ⟨x,he' ▸ ha',hx,t,ht,ht',fun j => by simpa only [Q,Fin.cons_succ] using hz j.succ⟩

/-- Multidimensional Szemerédi for a finite set of integer vectors.
One may take negative coordinates in the set of directions. -/
theorem multidimensional_szemeredi {d : ℕ} (V : Finset (Fin d → ℤ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, ∀ A : Finset (Fin d → ℕ),
      (∀ z ∈ A, ∀ i, z i ≤ N) → δ * (N : ℝ)^d ≤ A.card →
      ∃ x ∈ A, ∃ t : ℕ, 0 < t ∧ t ≤ M ∧
        ∀ v ∈ V, ∃ z ∈ A, ∀ i, (z i : ℤ) = x i + v i * t := by
  let P : Family d V.card := fun j i => C ((V.equivFin.symm j).val i) * X
  obtain ⟨M,hM,h⟩ := polynomial_szemeredi P (by simp [P]) hδ
  refine ⟨M,hM,?_⟩
  filter_upwards [h] with N hN
  intro A ha hm
  obtain ⟨x,hx,_,t,ht,ht',hz⟩ := hN A ha hm
  refine ⟨x,hx,t,ht,ht',fun v hv => ?_⟩
  simpa [P] using hz (V.equivFin ⟨v,hv⟩)

private def line (n : ℕ) : Vec 1 := fun _ => n

private lemma line_injective : Function.Injective line :=
  fun _ _ e => congrFun e 0

/-- Finite Szemerédi, with a positive common difference bounded in terms of k and δ. -/
theorem szemeredi (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
      A ⊆ Icc 1 N → δ * N ≤ A.card →
      ∃ x ∈ A, ∃ t : ℕ, 0 < t ∧ t ≤ M ∧ ∀ j < k, x + j * t ∈ A := by
  let P : Family 1 k := fun j _ => C (j.val : ℤ) * X
  obtain ⟨M,hM,h⟩ := polynomial_szemeredi P (by simp [P]) hδ
  refine ⟨M,hM,?_⟩
  filter_upwards [h] with N hN
  intro A ha hm
  have hi : ∀ z ∈ A.image line, ∀ i, z i ≤ N := by
    intro z hz i
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    exact (mem_Icc.mp (ha hn)).2
  obtain ⟨x,hx,_,t,ht,ht',hz⟩ := hN (A.image line) hi
    (by rwa [card_image_of_injective _ line_injective,pow_one])
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
  refine ⟨a,ha',t,ht,ht',fun j hj => ?_⟩
  obtain ⟨z,hz',he⟩ := hz ⟨j,hj⟩
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz'
  have e : b = a + j * t := by apply Int.ofNat_inj.mp; simpa [P,line] using he 0
  exact e ▸ hb


end Progressions.Named
end

namespace PolynomialSzemeredi

alias polynomial_van_der_waerden := Progressions.Named.polynomial_van_der_waerden
alias polynomial_multiple_recurrence := Progressions.Named.polynomial_multiple_recurrence
alias polynomial_szemeredi := Progressions.Named.polynomial_szemeredi
alias multidimensional_szemeredi := Progressions.Named.multidimensional_szemeredi
alias szemeredi := Progressions.Named.szemeredi
alias uniform_polynomial_count := Progressions.Named.uniform_polynomial_count

end PolynomialSzemeredi
