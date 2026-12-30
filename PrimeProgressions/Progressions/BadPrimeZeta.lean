import Progressions.BadPrimeProduct
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-! Absolute bounds for the zeta function and its reciprocal in the
half-plane of convergence, from finite Euler products. -/

open Finset Real PrimeLattice.IndependentBases

noncomputable section
namespace Progressions.Selberg


open PrimeBounds Filter
open scoped Topology
variable {s : ℂ}

def zetaPartial (s : ℂ) (Z : ℝ) :=
  ∏ p ∈ smallPrimes Z, (1 - (p:ℂ)^(-s))⁻¹

theorem zetaPartial_limit (hs : 1 < s.re) :
    Tendsto (fun n : ℕ => zetaPartial s n) atTop (𝓝 (riemannZeta s)) := by
  simpa only [Function.comp_def,zetaPartial,smallPrimes,Nat.floor_natCast,Nat.primesBelow]
    using (riemannZeta_eulerProduct hs).comp (tendsto_add_atTop_nat 1)

theorem zetaPartial_bound (hs : 1 < s.re) (Z : ℝ) :
    ‖zetaPartial s Z‖ ≤ 1 + 1/(s.re - 1) ∧ ‖(zetaPartial s Z)⁻¹‖ ≤ 1 + 1/(s.re - 1) := by
  have h (p : ℕ) (hp : p.Prime) :
      ‖(1 - (p:ℂ)^(-s))⁻¹‖ ≤ (1 - (p:ℝ)^(-1-(s.re-1)))⁻¹ ∧
      ‖1 - (p:ℂ)^(-s)‖ ≤ (1 - (p:ℝ)^(-1-(s.re-1)))⁻¹ := by
    let r := (p:ℝ)^(-s.re)
    have h0 : 0 < r := by have := hp.pos; unfold r; positivity
    have h1 : r < 1 := rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
    have hn : ‖(p:ℂ)^(-s)‖ = r := by
      rw [Complex.norm_natCast_cpow_of_pos hp.pos,Complex.neg_re]
    rw [show -1-(s.re-1) = -s.re by ring]
    constructor
    · have hb := norm_sub_norm_le (1:ℂ) ((p:ℂ)^(-s))
      rw [norm_one,hn] at hb
      rw [norm_inv]
      exact inv_anti₀ (sub_pos.mpr h1) hb
    · apply (norm_sub_le _ _).trans
      rw [norm_one,hn,← one_div,le_div_iff₀ (sub_pos.mpr h1)]
      change (1+r)*(1-r) ≤ 1
      nlinarith [sq_nonneg r]
  rw [zetaPartial,← prod_inv_distrib,norm_prod,norm_prod]
  simp only [inv_inv]
  constructor
  · exact (prod_le_prod (fun _ _ => norm_nonneg _) (fun _ hp =>
      (h _ (mem_smallPrimes.mp hp).1).1)).trans (euler_shifted Z (sub_pos.mpr hs))
  · exact (prod_le_prod (fun _ _ => norm_nonneg _) (fun _ hp =>
      (h _ (mem_smallPrimes.mp hp).1).2)).trans (euler_shifted Z (sub_pos.mpr hs))

theorem zeta_bound (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ 1 + 1/(s.re - 1) ∧ ‖(riemannZeta s)⁻¹‖ ≤ 1 + 1/(s.re - 1) := by
  have h := zetaPartial_limit hs
  exact ⟨le_of_tendsto h.norm (Eventually.of_forall fun n => (zetaPartial_bound hs n).1),
    le_of_tendsto (h.inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)).norm
      (Eventually.of_forall fun n => (zetaPartial_bound hs n).2)⟩

end Progressions.Selberg
