import Progressions.PSZCompactOrbit
import Progressions.PSZCorrespondence
import Mathlib.MeasureTheory.Measure.Real

/-!
# Polynomial multiple recurrence for events with precompact orbit

The metric on events modulo null sets is the measure of their symmetric
difference. A finite colouring of each orbit by small-diameter sets is
enough, and no compactness assumption on the remaining events is needed.
-/

noncomputable section
open MeasureTheory Finset PrimeLattice
open scoped symmDiff

namespace Progressions.PSZ

section Event

variable {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : G → X → X} {A : Set X}

/-- The translates of the event admit finite covers of arbitrarily small
diameter in the measure algebra. -/
def CompactEvent (μ : Measure X) (T : G → X → X) (A : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℕ, ∃ χ : G → Fin r,
    ∀ x y, χ x = χ y → μ.real ((T x ⁻¹' A) ∆ (T y ⁻¹' A)) < ε

theorem CompactEvent.displacement (hc : CompactEvent μ T A)
    (hA : MeasurableSet A) (ht : ∀ g, MeasurePreserving (T g) μ μ)
    (hz : ∀ x, T 0 x = x) (hadd : ∀ g h x, T (g+h) x = T g (T h x)) :
    CompactDisplacement (fun g => μ.real ((T g ⁻¹' A) ∆ A)) := by
  have he (g h : G) : μ.real ((T (g-h) ⁻¹' A) ∆ A) =
      μ.real ((T g ⁻¹' A) ∆ (T h ⁻¹' A)) := by
    have hmeas := ((ht (g-h)).measurable hA).symmDiff hA
    rw [← (ht h).measureReal_preimage hmeas.nullMeasurableSet,Set.preimage_symmDiff]
    have heq : T h ⁻¹' (T (g-h) ⁻¹' A) = T g ⁻¹' A := by
      ext x
      simp only [Set.mem_preimage,←hadd,sub_add_cancel]
    rw [heq]
  refine ⟨?_,fun x y => ?_,fun ε hε => ?_⟩
  · simp [show T 0 = id from funext hz]
  · rw [he,symmDiff_comm (T y ⁻¹' A)]
    exact measureReal_symmDiff_le _
  · obtain ⟨r,χ,hχ⟩ := hc ε hε
    exact ⟨r,χ,fun x y h => (he x y).trans_lt (hχ x y h)⟩

/-- A lower bound for the intersection when all translates are close to A.
No measurability assumption is required for the union bound. -/
theorem event_inter_lower {ι : Type} [Fintype ι] (B : ι → Set X)
    {ε : ℝ} (hs : ∀ i, μ.real (B i ∆ A) ≤ ε) :
    μ.real A - Fintype.card ι * ε ≤ μ.real (⋂ i, B i) := by
  have hsub : A ⊆ (⋂ i, B i) ∪ ⋃ i, B i ∆ A := by
    intro x hx
    by_cases h : ∀ i, x ∈ B i
    · exact Or.inl (Set.mem_iInter.mpr h)
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_symmDiff.mpr (Or.inr ⟨hx,hi⟩)⟩)
  have hu : μ.real (⋃ i, B i ∆ A) ≤ (Fintype.card ι : ℝ) * ε := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) (fun i _ => hs i))
  exact sub_le_iff_le_add.mpr <| (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add_right hu _))

/-- Polynomial recurrence in the compact case with a positive lower
Cesàro bound. The degree bound D, number of maps and compactness data
are the only inputs besides the mass of A. -/
theorem CompactEvent.recurrence (hc : CompactEvent μ T A)
    (hA : MeasurableSet A) (ha : 0 < μ.real A)
    (ht : ∀ g, MeasurePreserving (T g) μ μ)
    (hz : ∀ x, T 0 x = x) (hadd : ∀ g h x, T (g+h) x = T g (T h x))
    {ι : Type} [Fintype ι] {D : ℕ} (P : ι → ℕ → G)
    (hp : ∀ i, BasedPoly D (P i)) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ M, K ≤ M →
      c ≤ (∑ n ∈ Icc 1 M, μ.real (⋂ i, T (P i n) ⁻¹' A)) / M := by
  let ε := μ.real A / ((Fintype.card ι:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  refine (hc.displacement hA ht hz hadd).positive_mean P hp he he _
    (fun _ => measureReal_nonneg) (fun n hn => ?_)
  have heq : ε*((Fintype.card ι:ℝ)+1) = μ.real A := div_mul_cancel₀ _ (by positivity)
  exact le_trans (by linarith : ε ≤ μ.real A - Fintype.card ι * ε)
    (event_inter_lower _ (fun i => (hn i).le))

end Event

section Symbolic

variable {d D k : ℕ}

/-- Only the orbit of the coordinate event at zero is needed. -/
def CompactCoordinate (μ : Process d D) :=
  CompactEvent (μ : Measure (Lattice d D → Bool)) translate (atZero (Lattice d D))

theorem compact_cylinder_mean {μ : Process d D} (hμ : Invariant μ)
    (hd : 0 < μ (atZero (Lattice d D))) (hc : CompactCoordinate μ)
    (c : Fin k → Lattice d D) :
    ∃ b : ℝ, 0 < b ∧ ∃ K : ℕ, ∀ M, K ≤ M →
      b ≤ (∑ n ∈ Icc 1 M, (μ (cylinder (lift c n)) : ℝ)) / M := by
  have ha : 0 < (μ : Measure (Lattice d D → Bool)).real (atZero (Lattice d D)) :=
    NNReal.coe_pos.mpr hd
  exact CompactEvent.recurrence hc clopen_atZero.isOpen.measurableSet ha hμ
    (fun x => by ext g; simp [translate])
    (fun g h x => by ext a; simp [translate,add_assoc])
    (fun j t => lift c t j) (D:=D) (fun j => BasedPoly.grid (c j))

theorem compact_returns {μ : Process d D} (hμ : Invariant μ)
    (hd : 0 < μ (atZero (Lattice d D))) (hc : CompactCoordinate μ)
    (c : Fin k → Lattice d D) : Returns μ c := by
  obtain ⟨b,hb,K,hK⟩ := compact_cylinder_mean hμ hd hc c
  by_contra hn
  have hz (i : ℕ) (hi : i ∈ Icc 1 K) : (μ (cylinder (lift c i)) : ℝ) = 0 := by
    have hx : μ (cylinder (lift c i)) = 0 :=
      nonpos_iff_eq_zero.mp (le_of_not_gt (fun hp => hn ⟨i,(mem_Icc.mp hi).1,hp⟩))
    simp [hx]
  have h := hK K le_rfl
  rw [sum_eq_zero hz,zero_div] at h
  exact hb.not_ge h

end Symbolic
end Progressions.PSZ

