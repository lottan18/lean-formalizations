import LottTheorems.Simplex.Orthogonality
import LottTheorems.Simplex.Representation
import LottTheorems.Simplex.Cut
import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

/-! The actual squared-distance phase across an arbitrary vertex cut, §6.1. -/
namespace LottTheorems.Simplex
open Finset UnitAddTorus CircleMethod
noncomputable section

def simplexPhase {K d : ℕ} (θ : SimplexEdge K → ℝ) (z : Fin K → Point d) : ℝ :=
  ∑ e, θ e * (edgeDistance z e : ℝ)

/-- Evaluating the torus monomial at real representatives recovers the
ordinary complex exponential, with the sign in the configuration sum. -/
theorem mFourier_simplexPhase {K d : ℕ} (θ : SimplexEdge K → ℝ) (z : Fin K → Point d) :
    mFourier (edgeDistance z) (fun e => (θ e : UnitAddCircle)) = stdExp (simplexPhase θ z) := by
  change (∏ e, fourier (edgeDistance z e) (θ e : UnitAddCircle)) = _
  simp only [fourier_coe_apply,Complex.ofReal_one,div_one,stdExp_def,simplexPhase,
    Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  apply prod_congr rfl
  intro e _
  congr 1
  push_cast
  ring

/-- Both sides are extended by zero off their own vertices. Their mixed
squared-distance term has one dot product for each crossing edge. -/
def crossPhase {K d : ℕ} (θ : SimplexEdge K → ℝ) (l r : Fin K → Point d) : ℝ :=
  -2 * ∑ e, θ e * ((latticeDot (l e.val.1) (r e.val.2) +
                    latticeDot (r e.val.1) (l e.val.2) : ℤ) : ℝ)

private theorem split_distance {d : ℕ} (a b c f : Point d) :
    sqDist (a+b) (c+f) = sqDist a c + sqDist b f -
      2*(latticeDot a f + latticeDot b c) + 2*(latticeDot a b + latticeDot c f) := by
  simp only [sqDist,latticeDot,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  simp only [mul_add]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Exact decomposition for a cut of the complete graph. Zero extension means
the two one-sided phases require no convention about the orientation of an edge. -/
theorem simplexPhase_split {K d : ℕ} (θ : SimplexEdge K → ℝ) (l r : Fin K → Point d)
    (h : ∀ i, l i = 0 ∨ r i = 0) :
    simplexPhase θ (l+r) = simplexPhase θ l + crossPhase θ l r + simplexPhase θ r := by
  have hz (i : Fin K) : latticeDot (l i) (r i) = 0 := by
    rcases h i with hh|hh <;> simp [latticeDot,hh]
  have hdist (e : SimplexEdge K) : edgeDistance (l+r) e = edgeDistance l e + edgeDistance r e -
      2*(latticeDot (l e.val.1) (r e.val.2) + latticeDot (r e.val.1) (l e.val.2)) := by
    simpa only [edgeDistance,Pi.add_apply,hz,add_zero,mul_zero] using
      split_distance (l e.val.1) (r e.val.1) (l e.val.2) (r e.val.2)
  simp only [simplexPhase,crossPhase,hdist,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun e _ => by ring)

def cutExtension {K d : ℕ} (p : Fin K → Prop) [DecidablePred p]
    (x : {i // p i} → Point d) (i : Fin K) : Point d := if h : p i then x ⟨i,h⟩ else 0

theorem simplexPhase_on_cut {K d : ℕ} (p : Fin K → Prop) [DecidablePred p]
    (θ : SimplexEdge K → ℝ) (x : {i // p i} → Point d) (y : {i // ¬p i} → Point d) :
    stdExp (simplexPhase θ (cutExtension p x + cutExtension (fun i => ¬p i) y)) =
      stdExp (simplexPhase θ (cutExtension p x)) *
      stdExp (crossPhase θ (cutExtension p x) (cutExtension (fun i => ¬p i) y)) *
      stdExp (simplexPhase θ (cutExtension (fun i => ¬p i) y)) := by
  rw [simplexPhase_split, stdExp_add, stdExp_add]
  intro i
  by_cases hi : p i <;> simp [cutExtension,hi]

end
end LottTheorems.Simplex
