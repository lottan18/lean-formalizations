import Progressions.BadPrimeTail

/-! The dyadic decomposition in (6.3)–(6.5) of Lott–Ponagandla, v2.
The uniform bound for an incomplete rectangle gives the same estimate
in both ranges, including primes larger than the shortest side. -/

open Finset Real PrimeLattice.IndependentBases PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BadPrime
open PrimeBounds MvPolynomial PrimeLattice.BoxDuals

variable {n k D H w : ℕ} {Z : ℝ} {S : Finset ℕ} {c : ℤ}

def dyadic (S : Finset ℕ) (s : ℕ) := S.filter (fun p => Nat.log 2 p = s)

theorem mem_dyadic (hS : ∀ p ∈ S, p.Prime) {p s : ℕ} :
    p ∈ dyadic S s ↔ p ∈ S ∧ 2^s ≤ p ∧ p < 2^(s+1) := by
  rw [dyadic,mem_filter]
  exact and_congr_right fun hp => Nat.log_eq_iff (Or.inr ⟨by decide, (hS p hp).ne_zero⟩)

def smallScales (S : Finset ℕ) (H : ℕ) :=
  (S.image (Nat.log 2)).filter (fun s => (2:ℝ)^s ≤ (log H)^2)

def largeScales (S : Finset ℕ) (H : ℕ) :=
  (S.image (Nat.log 2)).filter (fun s => (log H)^2 < (2:ℝ)^s)

theorem sum_dyadic (S : Finset ℕ) (H : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ S, f p =
      (∑ s ∈ smallScales S H, ∑ p ∈ dyadic S s, f p) +
       ∑ s ∈ largeScales S H, ∑ p ∈ dyadic S s, f p := by
  have hm : ∀ p ∈ S, Nat.log 2 p ∈ S.image (Nat.log 2) := fun p hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hm f]
  unfold smallScales largeScales dyadic
  simp_rw [← not_le]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem dyadic_bound (hS : ∀ p ∈ S, p.Prime) (f g : ℕ → ℝ)
    (hsmall : ∀ s : ℕ, (2:ℝ)^s ≤ (log H)^2 →
      ∀ p ∈ S, 2^s ≤ p → p < 2^(s+1) → f p ≤ g p)
    (hlarge : ∀ s : ℕ, (log H)^2 < (2:ℝ)^s →
      ∀ p ∈ S, 2^s ≤ p → p < 2^(s+1) → f p ≤ g p) :
    ∑ p ∈ S, f p ≤ ∑ p ∈ S, g p := by
  have small : (∑ s ∈ smallScales S H, ∑ p ∈ dyadic S s, f p) ≤
      ∑ s ∈ smallScales S H, ∑ p ∈ dyadic S s, g p := by
    refine sum_le_sum fun s hs => sum_le_sum fun p hp => ?_
    obtain ⟨h, hlo, hhi⟩ := (mem_dyadic hS).mp hp
    exact hsmall s (mem_filter.mp hs).2 p h hlo hhi
  have large : (∑ s ∈ largeScales S H, ∑ p ∈ dyadic S s, f p) ≤
      ∑ s ∈ largeScales S H, ∑ p ∈ dyadic S s, g p := by
    refine sum_le_sum fun s hs => sum_le_sum fun p hp => ?_
    obtain ⟨h, hlo, hhi⟩ := (mem_dyadic hS).mp hp
    exact hlarge s (mem_filter.mp hs).2 p h hlo hhi
  rw [sum_dyadic S H f, sum_dyadic S H g]
  exact add_le_add small large

theorem dyadic_weight_sum (hS : ∀ p ∈ S, p.Prime) (s k : ℕ) :
    ∑ p ∈ dyadic S s, weight k p ≤ factor k * (((s:ℝ) + 1) * log 2)^k := by
  have hsub : dyadic S s ⊆ Ico (2^s) (2^(s+1)) := fun p hp =>
    mem_Ico.mpr ((mem_dyadic hS).mp hp).2
  have hcount : ((dyadic S s).card : ℝ) ≤ (2:ℝ)^s := by
    have hh := card_le_card hsub
    rw [Nat.card_Ico, pow_succ] at hh
    exact_mod_cast (show (dyadic S s).card ≤ 2^s by omega)
  have hf := factor_nonneg k
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  let B := factor k * (((s:ℝ) + 1) * log 2)^k
  have hb : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ ∑ _p ∈ dyadic S s, B / (2:ℝ)^s := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h, hlo, hhi⟩ := (mem_dyadic hS).mp hp
      have hp0 : 0 < (p:ℝ) := by exact_mod_cast (hS p h).pos
      have hp1 : (2:ℝ)^s ≤ p := by exact_mod_cast hlo
      have hp2 : log p ≤ ((s:ℝ) + 1) * log 2 := by
        have ht := log_le_log hp0 (show (p:ℝ) ≤ (2:ℝ)^(s+1) by exact_mod_cast hhi.le)
        simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using ht
      rw [weight, ← mul_div_assoc]
      exact div_le_div₀ hb (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (log_natCast_nonneg _) hp2 k) hf) (by positivity) hp1
    _ = ((dyadic S s).card : ℝ) * (B / (2:ℝ)^s) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2:ℝ)^s * (B / (2:ℝ)^s) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := mul_div_cancel₀ B (by positivity)

/-- Per interval, retain the incomplete-class error as a polynomial in
the scale divided by H. This bound applies to both (6.4) and (6.5). -/
theorem dyadic_piece (s k : ℕ) (hS : ∀ p ∈ S, p.Prime)
    {M : Fin n → ℕ} (hH : 0 < H) (hM : ∀ j, H ≤ M j) (a : Fin n → ℤ)
    (Q : MvPolynomial (Fin n) ℤ) (hD : Q.totalDegree ≤ D)
    (hq : ∀ p ∈ S, reduction p Q ≠ 0) :
    ∑ p ∈ dyadic S s, weight k p * average (fun x : Values M => hit p (eval (point a x) Q)) ≤
      factor k * (((s:ℝ) + 1) * log 2)^k *
        (((2:ℝ)^n * D) * (1/(2:ℝ)^s + 1/(H:ℝ))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (dyadic_weight_sum hS s k) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (weight_nonneg k p)
  obtain ⟨h,hlo,_⟩ := (mem_dyadic hS).mp hp
  refine (residue_average_of_reduction (hS p h) (hq p h) hD hH hM a).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hlo)) _) (by positivity)

/-- Sum (6.3) over the two ranges of scales. Keeping the prime weights
inside the intervals when summing the boundary error saves a factor of
log Z compared with summing the coarser per-interval bound. -/
theorem good_average_dyadic (hk : 0 < k) (hz : 2 ≤ Z)
    (hs : ∀ p ∈ S, p.Prime ∧ w < p ∧ (p:ℝ) ≤ Z)
    {M : Fin n → ℕ} (hH : 0 < H) (hM : ∀ j, H ≤ M j) (a : Fin n → ℤ)
    (Q : MvPolynomial (Fin n) ℤ) (hD : Q.totalDegree ≤ D)
    (hq : ∀ p ∈ S, ¬(p:ℤ) ∣ c → reduction p Q ≠ 0) :
    ∑ p ∈ S.filter (fun p : ℕ => ¬ (p:ℤ) ∣ c),
      weight k p * average (fun x : Values M => hit p (eval (point a x) Q)) ≤
      ((2:ℝ)^n * D) * (tail k w + 2 * factor k * ((log Z)^k / H)) := by
  let T := S.filter (fun p : ℕ => ¬ (p:ℤ) ∣ c)
  have hg : T ⊆ S := filter_subset _ _
  have hT : ∀ p ∈ T, p.Prime := fun p hp => (hs p (hg hp)).1
  have local_bound (p : ℕ) (hp : p ∈ T) :
      weight k p * average (fun x : Values M => hit p (eval (point a x) Q)) ≤
      ((2:ℝ)^n * D) * (weight k p / p + weight k p / H) := by
    have h := residue_average_of_reduction (hT p hp)
      (hq p (hg hp) (mem_filter.mp hp).2) hD hH hM a
    exact (mul_le_mul_of_nonneg_left h (weight_nonneg k p)).trans_eq (by ring)
  calc
    _ ≤ ∑ p ∈ T, ((2:ℝ)^n * D) * (weight k p / p + weight k p / H) := by
      apply dyadic_bound (H := H) hT
      · exact fun _ _ p hp _ _ => local_bound p hp
      · exact fun _ _ p hp _ _ => local_bound p hp
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← sum_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add (weight_tail hk (fun p hp => (hs p (hg hp)).2.1))
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact weight_upper hk hz (fun p hp => mem_smallPrimes.mpr
        ⟨(hs p (hg hp)).1,(hs p (hg hp)).2.2⟩)

end Progressions.BadPrime
