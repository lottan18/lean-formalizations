import LottTheorems.Simplex.KitaokaDensity
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Kitaoka's local and archimedean factors for the standard sum of d squares.
The density limit, the Euler product, and the bounds of Theorems B and C
are displayed explicitly as the arithmetic prerequisites. -/
namespace LottTheorems.Simplex
open Filter Topology
noncomputable section

def residueGramEquations {k d : ℕ} (Δ : Fin (k+1) → Point d) (m n : ℕ)
    (X : Fin k → Fin d → ZMod m) : Prop :=
  ∀ i j, ∑ t, X i t * X j t = (n:ZMod m) * (referenceGram Δ i j : ZMod m)

theorem residueGramEquations_of_representation {k d : ℕ} {Δ : Fin (k+1) → Point d} {n : ℕ}
    {Y : Fin k → Point d} (h : GramRepresentation (anchoredRows Δ) Y n) (m : ℕ) :
    residueGramEquations Δ m n (fun i t => (Y i t : ZMod m)) := by
  intro i j
  have hc := congrArg (Int.castRingHom (ZMod m)) (h i j)
  simpa [latticeDot,referenceGram] using hc

def residueGramCount {k d : ℕ} (Δ : Fin (k+1) → Point d) (m n : ℕ) : ℕ :=
  Nat.card {X // residueGramEquations Δ m n X}

def normalizedGramCount {k d : ℕ} (Δ : Fin (k+1) → Point d) (n : ℕ) (p : Nat.Primes) (t : ℕ) : ℝ :=
  ((p.val:ℝ)^((t:ℝ)*k*((k:ℝ)+1-2*d)/2)) * (residueGramCount Δ (p.val^t) n : ℝ)

/-- The standard archimedean coefficient for A=I_d in Siegel's formula. -/
def realGramFactor (k d : ℕ) : ℝ :=
  Real.pi^((k:ℝ)*(2*d-k+1)/4) * ∏ j : Fin k, (Real.Gamma (((d:ℝ)-(j.val:ℝ))/2))⁻¹

theorem realGramFactor_pos {k d : ℕ} (h : k ≤ d) : 0 < realGramFactor k d := by
  apply mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
  apply Finset.prod_pos
  intro j _
  apply inv_pos.mpr
  apply Real.Gamma_pos_of_pos
  have hj : (j.val:ℝ) < d := by exact_mod_cast (j.isLt.trans_le h)
  linarith

/-- Concrete local data, including convergence in both levels and primes. -/
structure GramLocalDensities {k d : ℕ} (Δ : Fin (k+1) → Point d) where
  atPrime : ℕ → Nat.Primes → ℝ
  product : ℕ → ℝ
  levelLimit : ∀ n : ℕ, 0 < n → ∀ p, Tendsto (normalizedGramCount Δ n p) atTop (𝓝 (atPrime n p))
  primeProduct : ∀ n : ℕ, 0 < n → HasProd (atPrime n) (product n)

/-- The quantitative representation-number input of Lemma 5.1 given the
classical local-density theorem and the stated error in the theta-series asymptotic. -/
theorem kitaokaLowerBound_of_classical_estimates {k d : ℕ} {Δ : Fin (k+1) → Point d}
    (hk : 0 < k) (hd : 2*k+3 ≤ d) (hne : Nondegenerate Δ) (ρ : GramLocalDensities Δ)
    (hB : ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop, c ≤ ρ.product n)
    (hC : ∃ E ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let detFactor := (((n:ℝ) • (referenceGram Δ).map (Int.cast : ℤ → ℝ)).det)^(((d-(k+1):ℕ):ℝ)/2)
      |(gramRepresentationCount (anchoredRows Δ) n : ℝ) - realGramFactor k d*ρ.product n*detFactor| ≤
        E*(gramMinimum Δ n : ℝ)^(((k:ℝ)+1-(d:ℝ)/2)/2)*detFactor) : KitaokaLowerBound Δ := by
  obtain ⟨c,hc,hprod⟩ := hB
  obtain ⟨E,hE,herror⟩ := hC
  exact kitaokaLowerBound_of_density_and_error hk hd hne ρ.product
    (realGramFactor_pos (by omega)) hc hE hprod herror

end
end LottTheorems.Simplex
