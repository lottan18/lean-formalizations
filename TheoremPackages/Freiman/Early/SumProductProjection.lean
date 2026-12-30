import Early.SumProductProjectionCyclic

/-! # From the product set to a two-dimensional additive configuration

Take the logarithms of a/min A. In a second coordinate take the
valuation at a prime distinguishing one ratio from one. This is
additive on the logarithms, including sums outside the set.
If all slopes agree, the integer values of the valuation place
the whole set in a common geometric progression. -/

noncomputable section
open Finset
open scoped Pointwise
namespace Early.SumProduct
namespace Projection
variable {A : Finset ℕ} {m a : ℕ} {x y d : ℝ}

def exponent (p : ℕ) (x : ℝ) : ℤ := padicValRat p (expQ x)

def ordinate (p : ℕ) (x : ℝ) : ℝ := exponent p x

theorem separating_prime (hm : 0 < m) (ha : 0 < a) (hne : a ≠ m) :
    ∃ p : ℕ, p.Prime ∧ exponent p (logAt m a) ≠ 0 := by
  by_contra h
  apply hne
  apply Nat.factorization_inj ha.ne' hm.ne'
  ext p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    have hz : exponent p (logAt m a) = 0 := by
      by_contra ht
      exact h ⟨p,hp,ht⟩
    rw [exponent,expQ_logAt hm ha,padicValRat.div (by positivity) (by positivity),
      padicValRat.of_nat,padicValRat.of_nat,sub_eq_zero] at hz
    rw [Nat.factorization_def a hp,Nat.factorization_def m hp]
    exact_mod_cast hz
  · rw [Nat.factorization_eq_zero_of_not_prime a hp,Nat.factorization_eq_zero_of_not_prime m hp]

theorem ordinate_add {p : ℕ} (hp : p.Prime) (hx : x ∈ ratLogs) (hy : y ∈ ratLogs) :
    ordinate p (x+y) = ordinate p x + ordinate p y := by
  have : Fact p.Prime := ⟨hp⟩
  unfold ordinate exponent
  rw [expQ_add hx hy,padicValRat.mul (expQ_pos hx).ne' (expQ_pos hy).ne',Int.cast_add]

theorem same_slope {p : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hv : exponent p x ≠ 0)
    (he : ordinate p y / y = ordinate p x / x) :
    y ∈ AddSubgroup.zmultiples (x / ordinate p x) := by
  have h : ordinate p x ≠ 0 := by unfold ordinate; exact_mod_cast hv
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨exponent p y,?_⟩
  rw [zsmul_eq_mul,← mul_div_assoc,div_eq_iff h,mul_comm y]
  exact (div_eq_div_iff hy hx).mp he

theorem distinct_slopes (hm : 0 < m) (hp : ∀ a ∈ A, 0 < a)
    (hmin : ∀ a ∈ A, m ≤ a) (h : ¬ OneGP A) {p : ℕ}
    (hx : x ∈ (logs m A).erase 0) (hv : exponent p x ≠ 0) :
    2 ≤ (((logs m A).erase 0).image (fun y => ordinate p y / y)).card := by
  by_contra hcard
  have hc := card_le_one.mp (show
      (((logs m A).erase 0).image (fun y => ordinate p y / y)).card ≤ 1 by omega)
  apply h
  have hx' := mem_erase.mp hx
  have hpos : 0 < x := by
    obtain ⟨a,ha,he⟩ := mem_image.mp hx'.2
    exact lt_of_le_of_ne ((logAt_nonneg hm (hmin a ha)).trans_eq he) hx'.1.symm
  apply oneGP_of_cyclic (d:=x / ordinate p x) hm hp hmin hx'.2 hpos
  intro y hy
  by_cases hy' : y = 0
  · rw [hy']
    exact AddSubgroup.zero_mem _
  exact same_slope hx'.1 hy' hv (hc _ (mem_image_of_mem _ (mem_erase.mpr ⟨hy',hy⟩))
    _ (mem_image_of_mem _ hx))

end Projection
open Projection

theorem projection {A : Finset ℕ} (hp : ∀ a ∈ A, 0 < a) (hk : 3 ≤ A.card)
    (h : ¬ OneGP A) :
    ∃ (B : Finset ℝ) (v : ℝ → ℝ), (∀ b ∈ B, 0 < b) ∧ B.card + 1 = A.card ∧
      ((insert 0 B) + (insert 0 B)).card = (A*A).card ∧ AdditiveOn v B ∧
      2 ≤ (B.image (fun b => v b / b)).card ∧ (TwoAP (insert 0 B) → TwoGP A) := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  let m := A.min' hA
  have hma : m ∈ A := min'_mem A hA
  have hm := hp m hma
  have hmin (a) (ha : a ∈ A) : m ≤ a := min'_le _ _ ha
  let B := (logs m A).erase 0
  have h0 : 0 ∈ logs m A := mem_image.mpr ⟨m,hma,logAt_self hm⟩
  have he : insert 0 B = logs m A := insert_erase h0
  have hcard : B.card + 1 = A.card := by
    rw [← logs_card hm hp,← he,card_insert_of_notMem (notMem_erase _ _)]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨a,ha,ha'⟩ := mem_image.mp (mem_erase.mp hx).2
  have hne : a ≠ m := by
    intro e
    apply (mem_erase.mp hx).1
    rw [← ha',e,logAt_self hm]
  obtain ⟨p,pp,hv⟩ := separating_prime hm (hp a ha) hne
  rw [ha'] at hv
  refine ⟨B,ordinate p,?_,hcard,?_,?_,distinct_slopes hm hp hmin h hx hv,?_⟩
  · intro b hb
    have ht := mem_erase.mp hb
    obtain ⟨k,hk,hkb⟩ := mem_image.mp ht.2
    exact lt_of_le_of_ne ((logAt_nonneg hm (hmin k hk)).trans_eq hkb) ht.1.symm
  · rw [he,logs_add_card hm hp]
  · intro u hu v hv'
    exact ordinate_add pp (logs_mem hm hp (mem_erase.mp hu).2)
      (logs_mem hm hp (mem_erase.mp hv').2)
  · rw [he]
    exact twoGP_of_twoAP hm hp hk

end Early.SumProduct
