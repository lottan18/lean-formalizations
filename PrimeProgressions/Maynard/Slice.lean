import Progressions.TwinSlice
import Progressions.TwinCRT
import PrimeGapsTheory.ArithmeticFunction.LYTransform.Basic
import PrimeGapsTheory.Sieve.Sums

/-! Auxiliary proof for the external lower bound in Theorem B.
The coefficients throughout are the Maynard coefficients used in
PrimeGapsTheory. The sieve in §§4–6 of the paper is separate. -/
open Finset PrimeGaps
open scoped Classical
noncomputable section
namespace Progressions.Twins.Slice

variable {k W R n p N : ℕ} {y : (Fin k → ℕ) →₀ ℝ}

def slicedY (p : ℕ) (i : Fin k) (R W : ℕ) (y : (Fin k → ℕ) →₀ ℝ) :=
  Finsupp.indicator (away (permissibleSupport k R W) p) fun r _ => slice p i y r

theorem slicedY_mem (p : ℕ) (i : Fin k) :
    (slicedY p i R W y).HasPermissibleSupport R W :=
  (Finsupp.support_indicator_subset ..).trans (filter_subset _ _)

lemma amplitude (hy : y.HasPermissibleSupport R W) (h : Fin k → ℕ)
    (n : ℕ) :
    (∑ d ∈ Fintype.piFinset (fun i => (n+h i).divisors), yToL y d) =
      ∑ r ∈ permissibleSupport k R W, y r * ψ h r n := by
  have inner (r : Fin k → ℕ) :
      (∑ d ∈ Fintype.piFinset (fun i => (n+h i).divisors),
        (∏ i, mob (d i)) * (if ∀ i, d i ∣ r i then
        y r / (∏ i, (Nat.totient (r i):ℝ)) else 0)) = y r * ψ h r n := by
    unfold ψ kernel partialSum
    simp_rw [prod_div_distrib,sum_filter]
    rw [prod_univ_sum,← mul_div_assoc,mul_sum,sum_div]
    apply sum_congr rfl
    intro d _
    rw [prod_ite_zero]
    simp only [mem_univ,forall_const]
    split <;> ring
  simp only [yToL_apply hy, Finsupp.sum, Int.cast_prod,Int.cast_mul,Int.cast_natCast,Nat.cast_prod,mul_sum]
  rw [sum_comm]
  refine (sum_congr rfl fun r _ => inner r).trans ?_
  exact sum_subset hy fun r _ hr => by rw [Finsupp.notMem_support_iff.mp hr,zero_mul]

lemma weight_slicedY (hy : y.HasPermissibleSupport R W)
    (hp : p.Prime) (h : Fin k → ℕ) (i : Fin k)
    (hn : ∀ j, p ∣ n+h j ↔ j = i) :
    PrimeGaps.weight h (yToL y) n = PrimeGaps.weight h (yToL (slicedY p i R W y)) n := by
  unfold PrimeGaps.weight
  rw [amplitude hy,amplitude (slicedY_mem p i)]
  congr 1
  rw [slice_identity hp (fun r hr => (mem_permissibleSupport_iff.mp hr).2.2)
    (fun r hr d hd => mem_permissibleSupport_of_dvd hr hd) _
    (fun r hr => Finsupp.notMem_support_iff.mp fun h => hr (hy h)) _ i hn]
  unfold slicedY
  simp only [Finsupp.indicator_apply,dite_eq_ite,ite_mul,zero_mul,← sum_filter]
  rw [show (permissibleSupport k R W).filter
    (fun r => r ∈ away (permissibleSupport k R W) p) =
      away (permissibleSupport k R W) p by ext; simp [away]]

lemma support_free (p : ℕ) (i : Fin k) :
    ∀ d ∈ (yToL (slicedY p i R W y)).support, ∀ j, ¬ p ∣ d j := by
  intro d hd j hdj
  rw [Finsupp.mem_support_iff,yToL_apply (slicedY_mem p i),Finsupp.sum] at hd
  obtain ⟨r,hr,h⟩ := exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp hd).2
  have hf := (mem_filter.mp (Finsupp.support_indicator_subset _ _ hr)).2
  split at h
  · rename_i ht
    exact hf ((hdj.trans (ht j)).trans (dvd_prod_of_mem r (mem_univ j)))
  · exact h rfl

theorem weight_support (h : Fin k → ℕ) (L : (Fin k → ℕ) →₀ ℝ) (hn : 0 < n) :
    PrimeGaps.weight h L n = tupleWeight h L.support L n := by
  unfold PrimeGaps.weight tupleWeight
  congr 1
  rw [← sum_filter]
  let D := Fintype.piFinset (fun i => (n+h i).divisors)
  have he : L.support.filter (fun d => ∀ i, d i ∣ n+h i) = D.filter (fun d => d ∈ L.support) := by
    ext d
    simp [D,Fintype.mem_piFinset,Nat.mem_divisors,hn.ne',and_comm]
  rw [he]
  exact (sum_subset (filter_subset _ _) fun d hd ht => Finsupp.notMem_support_iff.mp
    (fun hh => ht (mem_filter.mpr ⟨hd,hh⟩))).symm

theorem prime_hit {h : Fin k → ℕ} (hi : Function.Injective h)
    (hh : ∀ i, h i < p) {i : Fin k} (hn : p ∣ n+h i) (j : Fin k) :
    p ∣ n+h j ↔ j = i := by
  refine ⟨fun hj => hi ?_, fun he => he.symm ▸ hn⟩
  exact (Nat.ModEq.add_left_cancel' n ((Nat.modEq_zero_iff_dvd.mpr hj).trans
    (Nat.modEq_zero_iff_dvd.mpr hn).symm)).eq_of_lt_of_lt (hh j) (hh i)

theorem per_prime (hy : y.HasPermissibleSupport R W) {h : Fin k → ℕ}
    (hi : Function.Injective h) (hp : p.Prime) (hw : ¬p ∣ W)
    (hh : ∀ i, h i < p) (i : Fin k) (b : ℕ) :
    let L := yToL (slicedY p i R W y)
    (∑ n ∈ (Ioc N (2*N)).filter (fun n => n % W = b ∧ p ∣ n+h i),
        PrimeGaps.weight h (yToL y) n) ≤
      (∑ n ∈ (Ioc N (2*N)).filter (fun n => n % W = b), PrimeGaps.weight h L n) / p +
      2 * (∑ d ∈ L.support, |L d|)^2 := by
  intro L
  have ht := crt_weight_le_Ioc (N:=N) hp hw (support_free (R:=R) (W:=W) (y:=y) p i) h L b (h i)
  refine le_trans (le_of_eq ?_) (ht.trans_eq ?_)
  · refine sum_congr rfl fun n hn => ?_
    obtain ⟨hn,_,hnp⟩ := mem_filter.mp hn
    rw [weight_slicedY hy hp h i (prime_hit hi hh hnp)]
    exact weight_support h L ((Nat.zero_le N).trans_lt (mem_Ioc.mp hn).1)
  · congr 2
    exact sum_congr rfl fun n hn => (weight_support h L
      ((Nat.zero_le N).trans_lt (mem_Ioc.mp (mem_filter.mp hn).1).1)).symm

end Progressions.Twins.Slice
