import Progressions.PSZFinite
import Progressions.PSZLimit
import Progressions.Recurrence

/-! Reduction of the finite multidimensional polynomial Szemerédi theorem
to one positive-measure cylinder for a stationary binary process. -/

noncomputable section
open MeasureTheory PrimeLattice
namespace Progressions.PSZ

variable {d D k : ℕ}

abbrev Lattice (d D : ℕ) := GridIndex d D
abbrev Process (d D : ℕ) := ProbabilityMeasure (Lattice d D → Bool)

def project (d D m : ℕ) : Lattice d D →+ (Fin d → Fin D → ZMod m) where
  toFun g i l := (g i l : ZMod m)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- A failure at every scale gives one stationary binary process of positive
density missing every positive step. The loss in density is independent of T. -/
theorem missing_system (c : Fin k → Lattice d D) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ m : ℕ, 0 < m → ¬ PolynomialGridRecurrence m ρ c) :
    ∃ μ : Process d D, Invariant μ ∧ 0 < μ (atZero (Lattice d D)) ∧
      ∀ t : ℕ, 0 < t → μ (cylinder (lift c t)) = 0 := by
  have hδ : 0 < ρ / 2^(d*D) := by positivity
  suffices h' : ∀ T : ℕ, ∃ μ : Process d D, Invariant μ ∧
      ρ / 2^(d*D) ≤ (μ (atZero (Lattice d D)) : ℝ) ∧
      ∀ t : ℕ, 0 < t → t ≤ T → μ (cylinder (lift c t)) = 0 by
    obtain ⟨μ,hi,hd,ha⟩ := no_returns_limit (lift c) _ h'
    exact ⟨μ,hi,NNReal.coe_pos.mp (hδ.trans_le hd),ha⟩
  intro T
  obtain ⟨m,hm,f,hd,ha⟩ := torus_counterexamples c hρ h T
  obtain ⟨μ,hi,hf,havoid⟩ := finite_law (k:=k) (project d D m) f
  exact ⟨μ,hi,hd.trans_eq hf.symm,fun t ht ht' => havoid (lift c t) fun x => ha x t ht ht'⟩

def Returns (μ : Process d D) (c : Fin k → Lattice d D) : Prop :=
  ∃ t : ℕ, 0 < t ∧ 0 < μ (cylinder (lift c t))

def SymbolicRecurrence : Prop :=
  ∀ d D k : ℕ, ∀ c : Fin k → Lattice d D, ∀ μ : Process d D, Invariant μ →
    0 < μ (atZero (Lattice d D)) → Returns μ c

theorem grid_of_symbolic (h : SymbolicRecurrence) : GridInput := by
  intro d D k c ρ hρ
  by_contra! hmiss
  obtain ⟨μ,hi,hd,ha⟩ := missing_system c hρ hmiss
  obtain ⟨t,ht,hp⟩ := h d D k c μ hi hd
  exact hp.ne' (ha t ht)

theorem uniform_count_of_symbolic (h : SymbolicRecurrence)
    {P : Family d k} (hp : Vanishes P) : Recurrence P :=
  recurrence_of_grid (grid_of_symbolic h) hp

end Progressions.PSZ

