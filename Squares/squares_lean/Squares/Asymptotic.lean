import Squares.Statements
import Squares.Polynomial
import Squares.Corollary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic endpoint and the integer-set corollary

This module proves the full implication from `UpperBoundClaim` to
`SarkozyClaim`, including the change of the exponential constant. It does not
assume the Sárközy bound as an interface.
-/

noncomputable section
open Filter
open scoped Topology

namespace Squares

theorem decayScale_tendsto_atTop : Tendsto decayScale atTop atTop := by
  unfold decayScale
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hprod := hlog.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp hlog)
  simpa only [decayScale, Real.sqrt_eq_rpow, Function.comp_def] using
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hprod

/-- An explicit form of the final absorption of a fixed multiplicative loss. -/
theorem absorb_fixed_factor (c t C : ℝ) (hC : 0 < C)
    (hlarge : Real.log C ≤ c * t / 2) :
    C * Real.exp (-c * t) ≤ Real.exp (-(c / 2) * t) := by
  conv_lhs => lhs; rw [← Real.exp_log hC]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

/-- Appendix A applied directly to a finite set of integers, matching the
integer-based statement of `SarkozyClaim`. -/
theorem integer_witness_cardinality_bound (N : ℕ) (A : Finset ℤ)
    (hA : A ⊆ Finset.Icc 1 (N : ℤ)) (hfree : SquareDifferenceFree A)
    (a₀ : ℝ) (a : ℕ → ℝ) (hP : IsSquareWitness (Nat.sqrt N) a₀ a) :
    (A.card : ℝ) ≤ a₀ * (2 * N + 1) := by
  let B := A.image Int.toNat
  have hxnonneg : ∀ x ∈ A, 0 ≤ x := by
    intro x hx
    have := (Finset.mem_Icc.mp (hA hx)).1
    omega
  have hcard : B.card = A.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy heq
    have h := congrArg (fun n : ℕ => (n : ℤ)) heq
    simpa only [Int.toNat_of_nonneg (hxnonneg x hx),
      Int.toNat_of_nonneg (hxnonneg y hy)] using h
  have hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ N := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have hb := Finset.mem_Icc.mp (hA hx)
    omega
  have hfB : ∀ x ∈ B, ∀ y ∈ B, ∀ n : ℕ, 1 ≤ n → x + n ^ 2 ≠ y := by
    intro x hx y hy n hn heq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have heq' := congrArg (fun k : ℕ => (k : ℤ)) heq
    push_cast at heq'
    rw [Int.toNat_of_nonneg (hxnonneg u hu), Int.toNat_of_nonneg (hxnonneg v hv)] at heq'
    apply hfree v hv u hu n (by omega)
    linarith
  have hbound := Corollary.square_free_cardinality_bound_sqrt N B a₀ a hB hfB
    (witness_constant_nonneg hP) hP.1 hP.2
  simpa only [hcard] using hbound

/-- The complete eventual corollary, including absorption of `2N+1` into
the exponential after decreasing its positive constant. -/
theorem upperBoundClaim_implies_sarkozyClaim (hupper : UpperBoundClaim) : SarkozyClaim := by
  obtain ⟨c, hc, N₀, hupper⟩ := hupper
  have hlarge : ∀ᶠ N : ℕ in atTop, 2 * Real.log 3 / c ≤ decayScale N :=
    decayScale_tendsto_atTop.eventually_ge_atTop _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hlarge
  refine ⟨c / 2, by positivity, max (max N₀ N₁) 1, ?_⟩
  intro N hN A hA hfree
  have hN₀ : N₀ ≤ N := (le_max_left N₀ N₁).trans ((le_max_left _ _).trans hN)
  have hN₁' : N₁ ≤ N := (le_max_right N₀ N₁).trans ((le_max_left _ _).trans hN)
  have hNpos : 1 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨a₀, a, hP, ha₀, ha⟩ := hupper N hN₀
  have hdec : Real.log 3 ≤ c * decayScale N / 2 := by
    have := (div_le_iff₀ hc).mp (hN₁ N hN₁')
    nlinarith
  have hexp := absorb_fixed_factor c (decayScale N) 3 (by norm_num) hdec
  calc
    (A.card : ℝ) ≤ a₀ * (2 * N + 1) :=
      integer_witness_cardinality_bound N A hA hfree a₀ a hP
    _ ≤ Real.exp (-c * decayScale N) * (2 * N + 1) := by gcongr
    _ ≤ (N : ℝ) * (3 * Real.exp (-c * decayScale N)) := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
      nlinarith [Real.exp_pos (-c * decayScale N)]
    _ ≤ (N : ℝ) * Real.exp (-(c / 2) * decayScale N) :=
      mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)

end Squares
