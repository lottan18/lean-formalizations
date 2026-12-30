import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic

/-! Section 4. The compatible residues at a chosen family of p-adic roots.
Adapted from Andrew Lott’s earlier Lean work. -/
open Polynomial Filter Topology Finset PadicInt
noncomputable section
namespace GroupIntersective

def IsIntersective (h : ℤ[X]) : Prop :=
  ∀ q : ℕ, 0 < q → ∃ n : ℤ, h.eval n ≠ 0 ∧ (q : ℤ) ∣ h.eval n

/-- Compactness gives a p-adic root from the solutions modulo all p-powers. -/
theorem padic_root {f : ℤ[X]} (hi : IsIntersective f) (p : ℕ) [hp : Fact p.Prime] :
    ∃ z : ℤ_[p], aeval z f = 0 := by
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set ℤ_[p]).Nonempty) (f.continuous_aeval.norm.continuousOn)
  refine ⟨z, norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))⟩
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  apply ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (p : ℝ)⁻¹) (inv_lt_one_of_one_lt₀ h1))
  filter_upwards with n
  obtain ⟨x, _, hx⟩ := hi (p^n) (pow_pos hp.out.pos _)
  refine le_trans (hz (Set.mem_univ (x : ℤ_[p]))) ?_
  change ‖aeval (x : ℤ_[p]) f‖ ≤ _
  have he : aeval (x : ℤ_[p]) f = ((f.eval x : ℤ) : ℤ_[p]) := by
    simp [aeval_def, eval₂_eq_eval_map]
  rw [he, inv_pow, ← zpow_natCast, ← zpow_neg, PadicInt.norm_int_le_pow_iff_dvd]
  exact_mod_cast hx

/-- Choose the root before choosing the modulus of the progression. -/
def rootAt (h : ℤ[X]) (hi : IsIntersective h) (p : ℕ) [Fact p.Prime] :
    ℤ_[p] := (padic_root hi p).choose

theorem rootAt_eval (h : ℤ[X]) (hi : IsIntersective h) (p : ℕ)
    [Fact p.Prime] : aeval (rootAt h hi p) h = 0 :=
  (padic_root hi p).choose_spec

/-- The tuple of reductions modulo the exact prime powers dividing v. -/
def rootTuple (h : ℤ[X]) (hi : IsIntersective h) (v : ℕ)
    (p : v.primeFactors) : ZMod (p.val ^ v.factorization p.val) :=
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  PadicInt.toZModPow _ (rootAt h hi p.val)

/-- The unique representative in [0,v) with the prescribed reductions. -/
def positiveResidue (h : ℤ[X]) (hi : IsIntersective h) (v : ℕ) : ℕ :=
  if hv : v ≠ 0 then ((ZMod.equivPi v hv).symm (rootTuple h hi v)).val else 0

theorem positiveResidue_lt (h : ℤ[X]) (hi : IsIntersective h)
    {v : ℕ} (hv : 0 < v) : positiveResidue h hi v < v := by
  let : NeZero v := ⟨hv.ne'⟩
  rw [positiveResidue, dif_pos hv.ne']
  exact ZMod.val_lt _

variable (h : ℤ[X]) (hi : IsIntersective h)

/-- Reduction at any prime, including primes not dividing v. -/
theorem positiveResidue_mod {v : ℕ} (hv : 0 < v) (p : ℕ) [hp : Fact p.Prime] :
    (positiveResidue h hi v : ZMod (p ^ v.factorization p)) =
      toZModPow (v.factorization p) (rootAt h hi p) := by
  by_cases hpv : p ∣ v
  · let : NeZero v := ⟨hv.ne'⟩
    let i : v.primeFactors := ⟨p, Nat.mem_primeFactors.mpr ⟨hp.out,hpv,hv.ne'⟩⟩
    let φ := ZMod.equivPi v hv.ne'
    have he : φ (positiveResidue h hi v : ZMod v) = rootTuple h hi v := by
      rw [positiveResidue, dif_pos hv.ne', ZMod.natCast_zmod_val]
      exact φ.apply_symm_apply _
    rw [map_natCast] at he
    exact congrFun he i
  · rw [Nat.factorization_eq_zero_of_not_dvd hpv]
    let : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _

/-- The exact p-power congruence needed in the translation lemma. -/
theorem positiveResidue_padic {v : ℕ} (hv : 0 < v) (p : ℕ) [Fact p.Prime] :
    (p : ℤ_[p]) ^ v.factorization p ∣ rootAt h hi p - positiveResidue h hi v := by
  rw [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
    sub_eq_zero, positiveResidue_mod h hi hv p]

/-- The representative in the interval [0,v) is unique. -/
theorem positiveResidue_unique {v r : ℕ} (hr : r < v)
    (hcong : ∀ p : ℕ, ∀ [Fact p.Prime], p ∣ v →
      (r : ZMod (p ^ v.factorization p)) = toZModPow _ (rootAt h hi p)) :
    r = positiveResidue h hi v := by
  have hv : 0 < v := lt_of_le_of_lt (Nat.zero_le _) hr
  have he : (r : ZMod v) = positiveResidue h hi v := by
    apply (ZMod.equivPi v hv.ne').injective
    rw [map_natCast, map_natCast]
    funext p
    have hpf := Nat.mem_primeFactors.mp p.property
    let : Fact p.val.Prime := ⟨hpf.1⟩
    exact (hcong p.val hpf.2.1).trans (positiveResidue_mod h hi hv p.val).symm
  simpa only [ZMod.val_natCast_of_lt hr, ZMod.val_natCast_of_lt (positiveResidue_lt h hi hv)]
    using congrArg ZMod.val he

/-- The classes at v and at any divisor d agree modulo d. -/
theorem positiveResidue_coherent {v d : ℕ} (hv : 0 < v) (hd : d ∣ v) :
    positiveResidue h hi v ≡ positiveResidue h hi d [MOD d] := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hv
  rw [← ZMod.natCast_eq_natCast_iff]
  apply (ZMod.equivPi d hd0.ne').injective
  rw [map_natCast, map_natCast]
  funext p
  have hpf := Nat.mem_primeFactors.mp p.property
  let : Fact p.val.Prime := ⟨hpf.1⟩
  have hj := (Nat.factorization_le_iff_dvd hd0.ne' hv.ne').mpr hd p.val
  change (positiveResidue h hi v : ZMod (p.val ^ d.factorization p.val)) = positiveResidue h hi d
  rw [positiveResidue_mod h hi hd0 p.val, ← zmod_cast_comp_toZModPow _ _ hj,
    RingHom.comp_apply, ← positiveResidue_mod h hi hv p.val, map_natCast]

/-- Vanishing at the chosen residue. -/
theorem positiveResidue_eval {v : ℕ} (hv : 0 < v) :
    aeval (positiveResidue h hi v : ZMod v) h = 0 := by
  apply (ZMod.equivPi v hv.ne').injective
  funext p
  let φ := (Pi.evalRingHom _ p).comp (ZMod.equivPi v hv.ne').toRingHom
  let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  change φ (aeval (positiveResidue h hi v : ZMod v) h) = φ 0
  have eval_map (x : ZMod v) : φ (aeval x h) = aeval (φ x) h :=
    (aeval_algHom_apply φ.toIntAlgHom x h).symm
  rw [eval_map, map_zero, map_natCast]
  change aeval (positiveResidue h hi v : ZMod (p.val ^ v.factorization p.val)) h = 0
  rw [positiveResidue_mod h hi hv p.val]
  let π := toZModPow (p := p.val) (v.factorization p.val)
  exact (aeval_algHom_apply π.toIntAlgHom (rootAt h hi p.val) h).trans
    (by rw [rootAt_eval, map_zero])

/-- Every integer on the progression gives a multiple of v. -/
theorem positiveResidue_dvd {v : ℕ} (hv : 0 < v) (x : ℤ) :
    (v : ℤ) ∣ h.eval ((positiveResidue h hi v : ℤ) + v * x) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let n := (positiveResidue h hi v : ℤ) + v*x
  have he : (n : ZMod v) = positiveResidue h hi v := by simp [n]
  exact (aeval_algebraMap_apply_eq_algebraMap_eval (A := ZMod v) n h).symm.trans
    ((congrArg (fun y : ZMod v => aeval y h) he).trans (positiveResidue_eval h hi hv))

end GroupIntersective
