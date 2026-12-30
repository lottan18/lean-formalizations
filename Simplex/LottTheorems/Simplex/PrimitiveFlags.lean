import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Module.Submodule.Map
import LottTheorems.Simplex.FlagMean

/-! # Transport of primitive two-step lattice flags (Lemma B.3)
Primitivity here means saturation inside the ambient lattice. Integral
linear changes of coordinates carry such flags injectively to flags with
the same ranks. The two determinant distortion bounds then control both
height cutoffs in the injection used for local averaging.
-/
namespace LottTheorems.Simplex
noncomputable section
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]

/-- A is saturated as a sublattice of L. -/
def PrimitiveInLattice (L A : Submodule ℤ E) : Prop :=
  A ≤ L ∧ ∀ (r : ℤ), r ≠ 0 → ∀ x ∈ L, r • x ∈ A → x ∈ A

theorem PrimitiveInLattice.map {L A : Submodule ℤ E} (h : PrimitiveInLattice L A)
    (g : E →ₗ[ℤ] F) (hg : Function.Injective g) : PrimitiveInLattice (L.map g) (A.map g) := by
  refine ⟨Submodule.map_mono h.1, ?_⟩
  rintro r hr _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have he' : y = r • x := hg (by simpa using he)
  exact ⟨x,h.2 r hr x hx (he' ▸ hy),rfl⟩

/-- Rational flags of type (p,q) inside an ambient lattice L. -/
def PrimitiveLatticeFlag (L : Submodule ℤ E) (p q : ℕ) :=
  {AB : Submodule ℤ E × Submodule ℤ E //
    PrimitiveInLattice L AB.1 ∧ PrimitiveInLattice L AB.2 ∧ AB.1 ≤ AB.2 ∧
      Module.finrank ℤ AB.1 = p ∧ Module.finrank ℤ AB.2 = q}

/-- A coordinate transformation retains the entire ordered flag and both ranks. -/
def transportPrimitiveFlag (L : Submodule ℤ E) (p q : ℕ) (g : E →ₗ[ℤ] F)
    (hg : Function.Injective g) :
    PrimitiveLatticeFlag L p q ↪ PrimitiveLatticeFlag (L.map g) p q where
  toFun z := ⟨(z.val.1.map g,z.val.2.map g),z.property.1.map g hg,z.property.2.1.map g hg,
    Submodule.map_mono z.property.2.2.1,
    (Submodule.equivMapOfInjective g hg z.val.1).finrank_eq.symm.trans z.property.2.2.2.1,
    (Submodule.equivMapOfInjective g hg z.val.2).finrank_eq.symm.trans z.property.2.2.2.2⟩
  inj' := by
    intro a b h
    apply Subtype.ext
    apply Prod.ext
    · exact Submodule.map_injective_of_injective hg (congrArg (fun z => z.val.1) h)
    · exact Submodule.map_injective_of_injective hg (congrArg (fun z => z.val.2) h)

/-- The concrete flag transport sends the original height window into the
enlarged one when the two ranks have uniform determinant distortion. -/
theorem transportPrimitiveFlag_height {L : Submodule ℤ E} {p q : ℕ}
    (g : E →ₗ[ℤ] F) (hg : Function.Injective g)
    (h₀ : Submodule ℤ E → ℝ) (h₁ : Submodule ℤ F → ℝ)
    {c₁ c₂ H₁ H₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (D₁ : ∀ A, PrimitiveInLattice L A → Module.finrank ℤ A = p → h₁ (A.map g) ≤ c₁*h₀ A)
    (D₂ : ∀ A, PrimitiveInLattice L A → Module.finrank ℤ A = q → h₁ (A.map g) ≤ c₂*h₀ A) :
    Nonempty ({z : PrimitiveLatticeFlag L p q // h₀ z.val.1 ≤ H₁ ∧ h₀ z.val.2 ≤ H₂} ↪
      {z : PrimitiveLatticeFlag (L.map g) p q // h₁ z.val.1 ≤ c₁*H₁ ∧ h₁ z.val.2 ≤ c₂*H₂}) := by
  let T := transportPrimitiveFlag L p q g hg
  refine ⟨⟨fun z => ⟨T z.val,?_,?_⟩,?_⟩⟩
  · exact (D₁ _ z.val.property.1 z.val.property.2.2.2.1).trans (mul_le_mul_of_nonneg_left z.property.1 hc₁)
  · exact (D₂ _ z.val.property.2.1 z.val.property.2.2.2.2).trans (mul_le_mul_of_nonneg_left z.property.2 hc₂)
  · intro a b h
    exact Subtype.ext (T.injective (congrArg Subtype.val h))

end
end LottTheorems.Simplex
