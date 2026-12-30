import GroupIntersective.Positive

/-! Theorem 1.1, arXiv 2605.16216v2. The hypothesis that remains here
is the density increment scheme in Proposition 5.1. -/
noncomputable section
open Polynomial Real Filter Finset
open scoped Classical
namespace GroupIntersective

/-- Positive inputs only. Zero differences are allowed in the maximum. -/
def D (h : ℤ[X]) (X : ℝ) : ℕ :=
  ((box X).powerset.filter (fun A : Finset ℤ => Avoids h ↑A)).sup Finset.card

theorem le_D {X : ℝ} {h : ℤ[X]} {A : Finset ℤ}
    (hA : A ⊆ box X) (hf : Avoids h ↑A) : A.card ≤ D h X :=
  le_sup (s := (box X).powerset.filter (fun A : Finset ℤ => Avoids h ↑A)) (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hA,hf⟩)

theorem D_attained (h : ℤ[X]) (X : ℝ) :
    ∃ A : Finset ℤ, A ⊆ box X ∧ Avoids h ↑A ∧ A.card = D h X := by
  have hne : ((box X).powerset.filter (fun A : Finset ℤ => Avoids h ↑A)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Avoids]⟩⟩
  obtain ⟨A,hA,he⟩ := exists_mem_eq_sup _ hne Finset.card
  obtain ⟨ha,hf⟩ := mem_filter.mp hA
  exact ⟨A,mem_powerset.mp ha,hf,he.symm⟩

/-- The mode of application of Proposition 5.1 after the reduction (4.3). -/
def DensityIncrement : Prop :=
  ∀ (h : ℤ[X]) (hi : IsIntersective h), 2 ≤ h.natDegree → PositiveShape h →
    ∀ ε : ℝ, 0 < ε → Proposition_5_1 hi ε

/-- Theorem 1.1. -/
def Theorem_1_1 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ < 1/2 → ∀ h : ℤ[X], IsIntersective h → 2 ≤ h.natDegree →
    ∃ c₀ Xmin : ℝ, 0 < c₀ ∧ 0 < Xmin ∧ ∀ X : ℝ, Xmin < X →
      (D h X:ℝ) ≤ X * exp (-c₀ * (log X)^μ)

/-- The Section 5 proof of Theorem 1.1 assuming Proposition 5.1. -/
theorem theorem_1_1_of_proposition_5_1 (scheme : DensityIncrement) : Theorem_1_1 := by
  intro μ hμ hμ' h hi hk
  obtain ⟨g,hg,hd,hs,hfree⟩ := remark_4_4 hi hk
  have hk' : 2 ≤ g.natDegree := hd.symm ▸ hk
  obtain ⟨c,hc,hb⟩ := finset_bound_of_scheme hk' hs.integer hμ hμ' (scheme g hg hk' hs)
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp hb
  refine ⟨c,max X₀ 1,hc,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro X hX
  obtain ⟨A,hA,hf,he⟩ := D_attained h X
  rw [← he]
  exact hX₀ X ((le_max_left _ _).trans hX.le) A hA (hfree _ hf)

end GroupIntersective
