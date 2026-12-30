import Progressions.TwinMass
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# A single extra prime in a squared divisor sum

Expand the square before imposing the additional congruence. For a
given pair of tuples the simultaneous congruences either have no
solution or form a single residue class modulo the least common
multiple. A new coprime modulus splits that class uniformly, up to
the two interval endpoint errors. No compatibility or pairwise
coprimality assumption is made between the tuple entries.
-/

open Finset
open scoped Classical
noncomputable section
namespace Progressions.Twins

variable {k N p q W : ℕ} {D : Finset (Fin k → ℕ)}

def tupleWeight (h : Fin k → ℕ) (D : Finset (Fin k → ℕ))
    (L : (Fin k → ℕ) → ℝ) (n : ℕ) : ℝ :=
  (∑ d ∈ D, if ∀ i, d i ∣ n+h i then L d else 0)^2

namespace CRT

theorem residue_error (N v : ℕ) (hq : 0 < q) :
    |(((Ioc N (2*N)).filter fun n => n ≡ v [MOD q]).card : ℝ) - (N:ℝ)/q| ≤ 1 := by
  let A := ((N:ℚ) - v) / q
  let B := (((2*N:ℕ):ℚ) - v) / q
  have hab : A ≤ B := div_le_div_of_nonneg_right (sub_le_sub_right
    (Nat.cast_le.mpr (by omega : N ≤ 2*N)) _) (by positivity)
  have h := Nat.Ioc_filter_modEq_card N (2*N) hq v
  change _ = max (⌊B⌋ - ⌊A⌋) 0 at h
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hab))] at h
  have he : (N:ℚ)/q = B - A := by
    unfold A B
    rw [← sub_div]
    push_cast
    ring
  have hz : |(((Ioc N (2*N)).filter fun n => n ≡ v [MOD q]).card : ℚ) - (N:ℚ)/q| ≤ 1 := by
    rw [he,← Int.cast_natCast (R:=ℚ),h,Int.cast_sub]
    exact abs_le.mpr ⟨by linarith [Int.floor_le A, Int.lt_floor_add_one B],
      by linarith [Int.floor_le B, Int.lt_floor_add_one A]⟩
  have hh := (Rat.cast_le (K:=ℝ)).mpr hz
  push_cast at hh
  exact hh

theorem prime_split (N v a : ℕ) (hp : 0 < p) (hq : 0 < q) (hc : q.Coprime p) :
    |(((Ioc N (2*N)).filter fun n => n ≡ v [MOD q] ∧ p ∣ n+a).card : ℝ) -
      (((Ioc N (2*N)).filter fun n => n ≡ v [MOD q]).card : ℝ)/p| ≤ 2 := by
  let u := p - a%p
  have hu : p ∣ u+a := by
    rw [Nat.dvd_iff_mod_eq_zero,← Nat.add_mod_mod,show u + a%p = p from
      Nat.sub_add_cancel (Nat.mod_lt a hp).le,Nat.mod_self]
  let z := Nat.chineseRemainder hc v u
  have he : ((Ioc N (2*N)).filter fun n => n ≡ v [MOD q] ∧ p ∣ n+a) =
      (Ioc N (2*N)).filter (fun n => n ≡ z.val [MOD q*p]) := by
    apply filter_congr
    intro n _
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
    constructor
    · rintro ⟨h₁,h₂⟩
      have hn : n ≡ u [MOD p] := Nat.ModEq.add_right_cancel' a
        (h₂.modEq_zero_nat.trans hu.zero_modEq_nat)
      exact ⟨h₁.trans z.property.1.symm,hn.trans z.property.2.symm⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₁.trans z.property.1,((h₂.trans z.property.2).add_right a).dvd_iff
        (dvd_refl _) |>.mpr hu⟩
  rw [he]
  have h₁ := residue_error N z.val (Nat.mul_pos hq hp)
  have h₂ := residue_error N v hq
  rw [Nat.cast_mul,← div_div] at h₁
  refine (abs_sub_le _ ((N:ℝ)/q/p) _).trans ?_
  rw [← sub_div,abs_div,Nat.abs_cast,abs_sub_comm ((N:ℝ)/q)]
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  exact (add_le_add h₁ ((div_le_one (by positivity : 0 < (p:ℝ))).mpr
    (h₂.trans hp'))).trans_eq (by norm_num)


def period (W : ℕ) (d e : Fin k → ℕ) :=
  W.lcm ((univ.lcm d).lcm (univ.lcm e))

def matchPair (h d e : Fin k → ℕ) (W b n : ℕ) :=
  n % W = b ∧ (∀ i, d i ∣ n+h i) ∧ (∀ i, e i ∣ n+h i)

theorem period_dvd (W : ℕ) (d e : Fin k → ℕ) :
    period W d e ∣ W * ((∏ i, d i) * (∏ i, e i)) := by
  have hd : univ.lcm d ∣ ∏ i, d i := lcm_dvd fun _ hi => dvd_prod_of_mem d hi
  have he : univ.lcm e ∣ ∏ i, e i := lcm_dvd fun _ hi => dvd_prod_of_mem e hi
  exact Nat.lcm_dvd (dvd_mul_right _ _)
    ((Nat.lcm_dvd (hd.trans (dvd_mul_right _ _)) (he.trans (dvd_mul_left _ _))).trans
      (dvd_mul_left _ _))

theorem period_coprime (hp : p.Prime) (hw : ¬p ∣ W) {d e : Fin k → ℕ}
    (hd : ∀ i, ¬p ∣ d i) (he : ∀ i, ¬p ∣ e i) :
    (period W d e).Coprime p := by
  apply Nat.Coprime.symm
  apply Nat.Coprime.of_dvd_right (period_dvd W d e)
  exact (hp.coprime_iff_not_dvd.mpr hw).mul_right
    ((Nat.Coprime.prod_right fun i _ => hp.coprime_iff_not_dvd.mpr (hd i)).mul_right
      (Nat.Coprime.prod_right fun i _ => hp.coprime_iff_not_dvd.mpr (he i)))

theorem tuple_congr {d h : Fin k → ℕ} {x y : ℕ}
    (hx : ∀ i, d i ∣ x+h i) (hy : ∀ i, d i ∣ y+h i) : x ≡ y [MOD univ.lcm d] := by
  rw [Nat.modEq_iff_dvd, Int.natCast_dvd]
  apply Finset.lcm_dvd
  intro i _
  have hi : x ≡ y [MOD d i] := Nat.ModEq.add_right_cancel' (h i)
    ((hx i).modEq_zero_nat.trans (hy i).zero_modEq_nat)
  exact Int.natCast_dvd.mp hi.dvd

theorem tuple_transport {d h : Fin k → ℕ} {x y : ℕ}
    (hc : x ≡ y [MOD univ.lcm d]) (hy : ∀ i, d i ∣ y+h i) :
    ∀ i, d i ∣ x+h i :=
  fun i => ((hc.add_right (h i)).dvd_iff (Finset.dvd_lcm (mem_univ i))).mpr (hy i)

theorem match_iff {h d e : Fin k → ℕ} {b v : ℕ} (hv : matchPair h d e W b v) (n : ℕ) :
    matchPair h d e W b n ↔ n ≡ v [MOD period W d e] := by
  obtain ⟨hv,hd,he⟩ := hv
  constructor
  · rintro ⟨hn,h₁,h₂⟩
    exact Nat.mod_lcm (show n ≡ v [MOD W] from hn.trans hv.symm)
      (Nat.mod_lcm (tuple_congr h₁ hd) (tuple_congr h₂ he))
  intro hn
  have hc := hn.of_dvd (Nat.dvd_lcm_right _ _)
  have hw : n % W = v % W := hn.of_dvd (Nat.dvd_lcm_left _ _)
  exact ⟨hw.trans hv,tuple_transport (hc.of_dvd (Nat.dvd_lcm_left _ _)) hd,
    tuple_transport (hc.of_dvd (Nat.dvd_lcm_right _ _)) he⟩


def pairCount (S : Finset ℕ) (h d e : Fin k → ℕ) : ℕ :=
  (S.filter fun n => (∀ i, d i ∣ n+h i) ∧ (∀ i, e i ∣ n+h i)).card

theorem pair_error (hp : p.Prime) (hw : ¬p ∣ W) {d e : Fin k → ℕ}
    (hd : ∀ i, ¬p ∣ d i) (he : ∀ i, ¬p ∣ e i) (N b a : ℕ) (h : Fin k → ℕ) :
    |(pairCount ((Ioc N (2*N)).filter fun n => n % W = b ∧ p ∣ n+a) h d e : ℝ)
       - pairCount ((Ioc N (2*N)).filter fun n => n % W = b) h d e / (p:ℝ)| ≤ 2 := by
  unfold pairCount
  rw [filter_filter,filter_filter]
  by_cases hs : ∃ v, matchPair h d e W b v
  · obtain ⟨v,hv⟩ := hs
    have hc := period_coprime hp hw hd he
    have hq : 0 < period W d e := Nat.pos_of_ne_zero fun hz =>
      (hp.coprime_iff_not_dvd.mp hc.symm) (hz.symm ▸ dvd_zero p)
    have h₁ : ((Ioc N (2*N)).filter fun n => (n % W = b ∧ p ∣ n+a) ∧
        (∀ i, d i ∣ n+h i) ∧ (∀ i, e i ∣ n+h i)) =
        (Ioc N (2*N)).filter (fun n => n ≡ v [MOD period W d e] ∧ p ∣ n+a) := by
      apply filter_congr
      intro n _
      rw [← match_iff hv]
      unfold matchPair
      tauto
    have h₂ : ((Ioc N (2*N)).filter fun n => n % W = b ∧
        (∀ i, d i ∣ n+h i) ∧ (∀ i, e i ∣ n+h i)) =
        (Ioc N (2*N)).filter (fun n => n ≡ v [MOD period W d e]) :=
      filter_congr fun n _ => match_iff hv n
    rw [h₁,h₂]
    exact prime_split _ _ _ hp.pos hq hc
  · rw [filter_eq_empty_iff.mpr (fun n _ hn => hs ⟨n,hn.1.1,hn.2⟩),
      filter_eq_empty_iff.mpr (fun n _ hn => hs ⟨n,hn.1,hn.2⟩)]
    norm_num

theorem expand (S : Finset ℕ) (h : Fin k → ℕ) (D : Finset (Fin k → ℕ))
    (L : (Fin k → ℕ) → ℝ) :
    ∑ n ∈ S, tupleWeight h D L n =
      ∑ d ∈ D, ∑ e ∈ D, (pairCount S h d e : ℝ) * (L d * L e) := by
  simp only [tupleWeight,sq,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [pairCount,← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hd : ∀ i, d i ∣ n+h i <;> by_cases he : ∀ i, e i ∣ n+h i <;> simp [hd,he]

end CRT


/-- Uniform discrepancy after inserting one additional prime. The bound
does not depend on N, W, or the least common multiples of the divisors. -/
theorem crt_weight_error (hp : p.Prime) (hw : ¬p ∣ W) (hd : ∀ d ∈ D, ∀ i, ¬p ∣ d i)
    (h : Fin k → ℕ) (L : (Fin k → ℕ) → ℝ) (b a : ℕ) :
    |(∑ n ∈ (Ioc N (2*N)).filter (fun n => n % W = b ∧ p ∣ n+a), tupleWeight h D L n)
      - (∑ n ∈ (Ioc N (2*N)).filter (fun n => n % W = b), tupleWeight h D L n) / p| ≤
      2 * (∑ d ∈ D, |L d|)^2 := by
  rw [CRT.expand,CRT.expand,sq,sum_mul_sum]
  have hdiv (f : (Fin k → ℕ) → ℝ) : (∑ d ∈ D, f d) / p = ∑ d ∈ D, f d / p := by
    simp only [div_eq_mul_inv,sum_mul]
  simp only [hdiv,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun d hd' => ?_
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun e he' => ?_
  rw [mul_div_right_comm,← sub_mul,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (CRT.pair_error hp hw (hd d hd') (hd e he') N b a h)
    (by positivity)

theorem crt_weight_le_Ioc (hp : p.Prime) (hw : ¬p ∣ W) (hd : ∀ d ∈ D, ∀ i, ¬p ∣ d i)
    (h : Fin k → ℕ) (L : (Fin k → ℕ) → ℝ) (b a : ℕ) :
    (∑ n ∈ (Ioc N (2*N)).filter (fun n => n % W = b ∧ p ∣ n+a), tupleWeight h D L n) ≤
      (∑ n ∈ (Ioc N (2*N)).filter (fun n => n % W = b), tupleWeight h D L n) / p +
      2 * (∑ d ∈ D, |L d|)^2 := by
  rw [add_comm]
  exact sub_le_iff_le_add.mp (abs_le.mp (crt_weight_error hp hw hd h L b a)).2

theorem crt_weight_le (hp : p.Prime) (hw : ¬p ∣ W) (hd : ∀ d ∈ D, ∀ i, ¬p ∣ d i)
    (h : Fin k → ℕ) (L : (Fin k → ℕ) → ℝ) (b a : ℕ) :
    (∑ n ∈ (dyadic N).filter (fun n => n % W = b ∧ p ∣ n+a), tupleWeight h D L n) ≤
      (∑ n ∈ (dyadic N).filter (fun n => n % W = b), tupleWeight h D L n) / p +
      2 * (∑ d ∈ D, |L d|)^2 := by
  have he : dyadic N = Ioc N (2*N) := Icc_succ_left_eq_Ioc _ _
  rw [he]
  exact crt_weight_le_Ioc hp hw hd h L b a

end Progressions.Twins
