import Progressions.PSZStructure
import Progressions.PSZObstruction

/-! Polynomial multiple recurrence on the symbolic shift, the finite
coefficient grid theorem, and Theorem E of the prime lattice paper. -/

open MeasureTheory PrimeLattice Polynomial
noncomputable section
namespace Progressions
namespace PSZ

/-- The symbolic process constructed by correspondence always has a
positive cylinder return. No mixing or compactness assumption is needed. -/
theorem symbolic : SymbolicRecurrence := by
  intro d D k c μ hi hp
  exact factor_returns hi hp c (shiftSystem hi).recurrence clopen_atZero.isOpen.measurableSet

/-- Polynomial Szemerédi for all finite coefficient grids. -/
theorem polynomial_grid : GridInput := grid_of_symbolic symbolic

end PSZ

/-- Theorem E, including the uniformity in W. -/
theorem theorem_E {d k : ℕ} {P : Family d k} (hp : Vanishes P) :
    Recurrence P := recurrence_of_grid PSZ.polynomial_grid hp

end Progressions

