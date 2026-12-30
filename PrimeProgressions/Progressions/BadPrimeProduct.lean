import Progressions.BadPrimeCompare
import Mathlib.Data.Nat.Totient

/-! Accumulating the errors in the Euler product, with each colliding
prime counted once irrespective of the number of colliding pairs. -/

open Finset Real PrimeLattice.IndependentBases

noncomputable section
namespace Progressions.Selberg


open PrimeBounds Filter
open scoped Topology
variable {α : Type} {p w J : ℕ} {Z : ℝ}

open scoped Classical in
def badMass (w : ℕ) (Z : ℝ) (h : α → ℤ) :=
  BadPrime.mass ((BadPrime.window w Z).filter (fun p => collide p h))

theorem badMass_nonneg (w : ℕ) (Z : ℝ) (h : α → ℤ) : 0 ≤ badMass w Z h :=
  BadPrime.mass_nonneg _

theorem norm_mul_error (a b : ℂ) :
    ‖a*b-1‖ + 1 ≤ (‖a-1‖+1)*(‖b-1‖+1) := by
  rw [show a*b-1 = (a-1)*b+(b-1) by ring,add_mul,one_mul]
  have hb := norm_sub_norm_le b 1
  rw [norm_one] at hb
  have hc := norm_add_le ((a-1)*b) (b-1)
  rw [norm_mul] at hc
  linarith [mul_le_mul_of_nonneg_left (show ‖b‖ ≤ ‖b-1‖ + 1 by linarith) (norm_nonneg (a-1))]

theorem norm_prod_error {ι : Type*} (s : Finset ι) {f : ι → ℂ} {e : ι → ℝ}
    (h : ∀ i ∈ s, ‖f i - 1‖ ≤ e i) :
    ‖(∏ i ∈ s, f i)-1‖ + 1 ≤ exp (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,exp_add]
    apply (norm_mul_error _ _).trans
    apply mul_le_mul _ (ih (fun j hj => h j (mem_insert_of_mem hj))) (by positivity) (exp_pos _).le
    exact (add_le_add_left (h i (mem_insert_self _ _)) _).trans (Real.add_one_le_exp _)

def squareTail (w : ℕ) :=
  (∑' p : ℕ, ((p:ℝ)⁻¹)^2) - ∑ p ∈ range (w+1), ((p:ℝ)⁻¹)^2

theorem squares_summable : Summable (fun p : ℕ => ((p:ℝ)⁻¹)^2) := by
  simp only [inv_pow]
  exact summable_nat_pow_inv.mpr (by norm_num)

theorem squareTail_zero : Tendsto squareTail atTop (𝓝 0) := by
  have ht := squares_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h := (tendsto_const_nhds (x := ∑' p : ℕ, ((p:ℝ)⁻¹)^2)).sub ht
  rw [sub_self] at h
  exact h

theorem squareTail_nonneg (w : ℕ) : 0 ≤ squareTail w :=
  sub_nonneg.mpr <| squares_summable.sum_le_tsum _ (fun _ _ => by positivity)

theorem squareTail_window (w : ℕ) (Z : ℝ) :
    ∑ p ∈ BadPrime.window w Z, ((p:ℝ)⁻¹)^2 ≤ squareTail w := by
  have hd : Disjoint (BadPrime.window w Z) (range (w+1)) := disjoint_left.mpr fun p hp hx =>
    (BadPrime.mem_window.mp hp).2.1.not_ge (Nat.lt_succ_iff.mp (mem_range.mp hx))
  rw [squareTail,le_sub_iff_add_le,← sum_union hd]
  exact squares_summable.sum_le_tsum _ (fun _ _ => by positivity)

theorem primes_partition (hwz : (w:ℝ) ≤ Z) :
    smallPrimes Z = smallPrimes w ∪ BadPrime.window w Z := by
  ext p
  simp only [mem_union,mem_smallPrimes,BadPrime.mem_window,Nat.cast_le]
  rcases le_or_gt p w with he|he
  · exact ⟨fun h => Or.inl ⟨h.1,he⟩,fun h => ⟨h.elim And.left And.left,(Nat.cast_le.mpr he).trans hwz⟩⟩
  simp only [he,he.not_ge,and_false,false_or,true_and]

theorem disjoint_window (w : ℕ) (Z : ℝ) :
    Disjoint (smallPrimes w) (BadPrime.window w Z) :=
  disjoint_left.mpr fun _ hp hx =>
    (BadPrime.mem_window.mp hx).2.1.not_ge (Nat.cast_le.mp (mem_smallPrimes.mp hp).2)

theorem totient_ratio (w : ℕ) :
    ((primorial w).totient:ℂ) / primorial w =
      ∏ p ∈ smallPrimes w, (1 - (p:ℂ)⁻¹) := by
  have he : (primorial w).primeFactors = smallPrimes w := by
    ext p
    simp only [Nat.mem_primeFactors,mem_smallPrimes,Nat.cast_le,(primorial_pos w).ne',
      ne_eq,not_false_eq_true,and_true]
    exact and_congr_right fun hp => hp.dvd_primorial_iff
  have hp := Nat.totient_eq_mul_prod_factors (primorial w)
  rw [he] at hp
  rw [div_eq_iff (by exact_mod_cast (primorial_pos w).ne'),mul_comm]
  have hh := congrArg (fun x : ℚ => (x:ℂ)) hp
  push_cast at hh
  exact hh

variable [Fintype α] [DecidableEq α] {z z' : α → ℂ}

def ratioAt (W b : ℕ) (h : α → ℤ) (z z' : α → ℂ) (p : ℕ) :=
  localFactor W b h p (shiftPower p ∘ z) (shiftPower p ∘ z') /
    approximate p (shiftPower p ∘ z) (shiftPower p ∘ z')

theorem window_comparison (hJ : Fintype.card α ≤ J) (w : ℕ) (Z : ℝ)
    (b : ℕ) (h : α → ℤ) (hz : ∀ i, 0 ≤ (z i).re) (hz' : ∀ i, 0 ≤ (z' i).re) :
    ‖(∏ p ∈ BadPrime.window w Z, ratioAt (primorial w) b h z z' p)-1‖+1 ≤
      exp (cost J * (squareTail w + badMass w Z h)) := by
  classical
  have he (p : ℕ) (hp : p ∈ BadPrime.window w Z) :
      ‖ratioAt (primorial w) b h z z' p - 1‖ ≤
        cost J * (((p:ℝ)⁻¹)^2 + if collide p h then (p:ℝ)⁻¹ else 0) := by
    have hpr := (BadPrime.mem_window.mp hp).1
    have hnd := mt hpr.dvd_primorial_iff.mp (BadPrime.mem_window.mp hp).2.1.not_ge
    have ha : ∀ i, ‖(shiftPower p ∘ z) i‖ ≤ 1 := fun i => shiftPower_bound hpr (hz i)
    have hc : ∀ i, ‖(shiftPower p ∘ z') i‖ ≤ 1 := fun i => shiftPower_bound hpr (hz' i)
    by_cases hh : collide p h
    · rw [if_pos hh]
      exact (bad_comparison hJ hpr hnd b h ha hc).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (cost_pos _).le)
    · rw [if_neg hh,add_zero]
      exact good_comparison hJ hpr hnd b hh ha hc
  apply (norm_prod_error _ he).trans
  rw [← mul_sum,sum_add_distrib,← sum_filter]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add (squareTail_window _ _) le_rfl)
    (cost_pos _).le)

end Progressions.Selberg
