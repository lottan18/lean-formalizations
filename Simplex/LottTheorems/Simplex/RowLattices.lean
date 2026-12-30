import LottTheorems.Simplex.PrimitiveFlags
import LottTheorems.Simplex.MatrixBox
import Mathlib.Data.Matrix.Mul

/-! # Saturated row lattices in the proof of Lemma B.1
The saturated integer row span is the inverse image of the rational
span under coordinatewise inclusion. Matrix orthogonality of the original
rows extends to the two saturated row lattices.
-/
namespace LottTheorems.Simplex
noncomputable section
open Matrix Submodule

def rationalInclusion (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) where
  toFun x i := (x i : ℚ)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp [zsmul_eq_mul]

def rationalRowSpan {s n : ℕ} (U : Fin s → Fin n → ℤ) : Submodule ℚ (Fin n → ℚ) :=
  span ℚ (Set.range (fun i => rationalInclusion n (U i)))

def saturatedRowLattice {s n : ℕ} (U : Fin s → Fin n → ℤ) : Submodule ℤ (Fin n → ℤ) :=
  ((rationalRowSpan U).restrictScalars ℤ).comap (rationalInclusion n)

theorem saturatedRowLattice_primitive {s n : ℕ} (U : Fin s → Fin n → ℤ) :
    PrimitiveInLattice ⊤ (saturatedRowLattice U) := by
  refine ⟨le_top,?_⟩
  intro r hr x _ hx
  change rationalInclusion n (r • x) ∈ rationalRowSpan U at hx
  change rationalInclusion n x ∈ rationalRowSpan U
  have he : rationalInclusion n (r • x) = (r:ℚ) • rationalInclusion n x := by
    ext j; simp [rationalInclusion, zsmul_eq_mul]
  rw [he] at hx
  have h₀ : (r:ℚ) ≠ 0 := by exact_mod_cast hr
  simpa [smul_smul,h₀] using (rationalRowSpan U).smul_mem (r:ℚ)⁻¹ hx

/-- The common orthogonal complement inside the integer lattice. -/
def integralOrthogonal {n : ℕ} (A : Submodule ℤ (Fin n → ℤ)) : Submodule ℤ (Fin n → ℤ) where
  carrier := {x | ∀ y ∈ A, x ⬝ᵥ y = 0}
  zero_mem' := fun _ _ => zero_dotProduct _
  add_mem' := fun hx hy z hz => by rw [add_dotProduct, hx _ hz, hy _ hz, add_zero]
  smul_mem' := fun c y hy z hz => by rw [smul_dotProduct, hy _ hz, smul_zero]

theorem integralOrthogonal_primitive {n : ℕ} (A : Submodule ℤ (Fin n → ℤ)) :
    PrimitiveInLattice ⊤ (integralOrthogonal A) := by
  refine ⟨le_top,?_⟩
  intro r hr x _ hx y hy
  have h := hx y hy
  rw [smul_dotProduct, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hr

private def dotKernel {n : ℕ} (x : Fin n → ℚ) : Submodule ℚ (Fin n → ℚ) where
  carrier := {y | x ⬝ᵥ y = 0}
  zero_mem' := dotProduct_zero _
  add_mem' := fun hy hz => by simp only [Set.mem_setOf_eq] at *; rw [dotProduct_add,hy,hz,add_zero]
  smul_mem' := fun a y hy => by simp only [Set.mem_setOf_eq] at *; rw [dotProduct_smul,hy,smul_zero]

/-- Every orthogonal pair gives precisely the containment used to produce the flag. -/
theorem saturatedRowLattice_le_orthogonal {s t n : ℕ} {U : Fin s → Fin n → ℤ}
    {V : Fin t → Fin n → ℤ} (h : ∀ i j, latticeDot (U i) (V j) = 0) :
    saturatedRowLattice U ≤ integralOrthogonal (saturatedRowLattice V) := by
  intro x hx y hy
  change rationalInclusion n x ∈ rationalRowSpan U at hx
  change rationalInclusion n y ∈ rationalRowSpan V at hy
  have ha (i) : rationalRowSpan V ≤ dotKernel (rationalInclusion n (U i)) := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change (∑ k, ((U i k : ℤ):ℚ) * ((V j k : ℤ):ℚ)) = 0
    exact_mod_cast h i j
  have hb : rationalRowSpan U ≤ dotKernel (rationalInclusion n y) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change rationalInclusion n y ⬝ᵥ rationalInclusion n (U i) = 0
    rw [dotProduct_comm]
    exact ha i hy
  have hab := hb hx
  change rationalInclusion n y ⬝ᵥ rationalInclusion n x = 0 at hab
  rw [dotProduct_comm] at hab
  change (∑ j, (x j : ℚ) * (y j : ℚ)) = 0 at hab
  change (∑ j, x j*y j) = 0
  exact_mod_cast hab

end
end LottTheorems.Simplex
