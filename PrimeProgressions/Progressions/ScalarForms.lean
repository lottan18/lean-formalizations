import Progressions.FormsInput
import Progressions.Majorant

/-! Scalar reduction of polynomial forms tests. Introducing a common
uniform x and independent uniform z keeps every vector average exact.
Only the estimates for the resulting scalar forms are external. -/
open Finset PrimeLattice.IndependentBases PrimeLattice.BoxDuals
noncomputable section
namespace Progressions.Forms
variable {d N W : ℕ} [NeZero N] {V T : Type*} [Fintype T]

def tensor (u : Fin d → ZMod N → ℝ) (y : Box d N) := ∏ i, u i (y i)

/-- The scalar average has one factor for each vertex and coordinate,
with scalar shift z_i+a(t,v)_i. -/
def scalarSubproduct (a : T → V → Box d N) (u : Fin d → ZMod N → ℝ) (S : Finset V) :=
  average fun t => average fun z : Box d N => average fun x : ZMod N =>
    ∏ v ∈ S, ∏ i, u i (x + (z i + a t v i))

def ScalarUniform (a : T → V → Box d N) (u : Fin d → ZMod N → ℝ) (η : ℝ) : Prop :=
  ∀ S : Finset V, |scalarSubproduct a u S - 1| ≤ η

theorem diagonal_translate (F : Box d N → ℝ) :
    average F = average (fun z : Box d N =>
      average (fun x : ZMod N => F ((fun _ => x) + z))) := by
  rw [average_comm]
  simp only [average_add_left,average_const]

theorem subproduct_eq_scalar (a : T → V → Box d N) (u : Fin d → ZMod N → ℝ) (S : Finset V) :
    subproduct a (tensor u) S =
      average fun t => average fun z : Box d N => average fun x : ZMod N =>
        ∏ v ∈ S, ∏ i, u i (x + (z i + a t v i)) := by
  unfold subproduct
  congr 1
  funext t
  rw [diagonal_translate]
  simp only [tensor,Pi.add_apply,add_assoc]

theorem uniform_iff_scalar (a : T → V → Box d N) (u : Fin d → ZMod N → ℝ) (η : ℝ) :
    Uniform a (tensor u) η ↔ ScalarUniform a u η := by
  simp only [Uniform,subproduct_eq_scalar,ScalarUniform,scalarSubproduct]

theorem uniform_of_scalar {a : T → V → Box d N} {u : Fin d → ZMod N → ℝ} {η : ℝ}
    (h : ∀ S : Finset V,
      |(average fun t => average fun z : Box d N => average fun x : ZMod N =>
          ∏ v ∈ S, ∏ i, u i (x + (z i + a t v i))) - 1| ≤ η) :
    Uniform a (tensor u) η :=
  (uniform_iff_scalar a u η).mpr h

/-- Coordinate Selberg weights for the prime lattice. -/
def primeCoordinate (χ : ℝ → ℝ) (W : ℕ) (ε : ℝ) (b : Vec d) (i : Fin d) (y : ZMod N) :=
  localWeight χ W ((N:ℝ)^ε) (W*y.val+b i)

omit [NeZero N] in
theorem majorant_zero_eq_tensor (χ : ℝ → ℝ) (W : ℕ) (ε : ℝ) (b : Vec d) :
    majorant (N:=N) {0} χ W ε b = tensor (primeCoordinate χ W ε b) := by
  funext y
  simp only [majorant,prod_singleton,add_zero,restored,tensor,primeCoordinate]

theorem majorant_uniform_iff_scalar (a : T → V → Box d N)
    (χ : ℝ → ℝ) (W : ℕ) (ε : ℝ) (b : Vec d) (η : ℝ) :
    Uniform a (majorant {0} χ W ε b) η ↔
      ScalarUniform a (primeCoordinate χ W ε b) η := by
  rw [majorant_zero_eq_tensor,uniform_iff_scalar]

theorem majorant_uniform_of_scalar {a : T → V → Box d N}
    {χ : ℝ → ℝ} {W : ℕ} {ε : ℝ} {b : Vec d} {η : ℝ}
    (h : ScalarUniform a (primeCoordinate χ W ε b) η) :
    Uniform a (majorant {0} χ W ε b) η :=
  (majorant_uniform_iff_scalar a χ W ε b η).mpr h

end Progressions.Forms
