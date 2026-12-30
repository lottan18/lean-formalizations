import GroupIntersective.Extract
import Mathlib.NumberTheory.Chebyshev

/-! The uniform random subsets in the proof of (12.8). The selection is
performed one coordinate at a time, by averaging over all M-element
subsets of each prime interval. This is iterated expectation for the
product distribution, including when two intervals coincide. -/
noncomputable section
open Real Finset
namespace GroupIntersective.Sparse

variable {T : Finset ℕ} {m : ℕ} {P : Finset (ℕ × ℕ)}

/-- Inclusion probability M/|T| after clearing the denominators. -/
theorem sample_count (hm : 1 ≤ m) {p : ℕ} (hp : p ∈ T) :
    T.card * ((T.powersetCard m).filter fun S => p ∈ S).card =
      (T.powersetCard m).card * m := by
  have h := card_filter_powersetCard_subset {p} T m
    (singleton_subset_iff.mpr hp) (by simpa using hm)
  simp only [singleton_subset_iff,card_singleton] at h
  rw [h,card_powersetCard]
  have hc : 1 ≤ T.card := card_pos.mpr ⟨_,hp⟩
  simpa only [Nat.sub_add_cancel hc,Nat.sub_add_cancel hm] using
    Nat.add_one_mul_choose_eq (T.card-1) (m-1)

theorem sample_energy (A : Finset ℤ) (ξ : ℝ) (f : ℕ × ℕ → ℕ)
    (h : ∀ x ∈ P, f x ∈ T) (hm : 1 ≤ m) (hm' : m ≤ T.card) :
    ∃ S ⊆ T, S.card = m ∧
      (m:ℝ) * energy A ξ P ≤ T.card * energy A ξ (P.filter fun x => f x ∈ S) := by
  let U := T.powersetCard m
  have he : ∑ _ ∈ U, (m:ℝ)*energy A ξ P =
      ∑ S ∈ U, (T.card:ℝ)*energy A ξ (P.filter fun x => f x ∈ S) := by
    rw [sum_const,nsmul_eq_mul]
    unfold energy
    simp_rw [sum_filter]
    rw [← mul_sum,sum_comm,← mul_assoc,mul_sum,mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
    congr 1
    exact_mod_cast (sample_count hm (h _ hx)).symm
  obtain ⟨S,hS,hs⟩ := exists_le_of_sum_le (powersetCard_nonempty.mpr hm') he.le
  exact ⟨S,(mem_powersetCard.mp hS).1,(mem_powersetCard.mp hS).2,hs⟩

theorem log_primes {x : ℝ} (hx : 0 ≤ x) :
    ∑ p ∈ smallPrimes x, log p ≤ 2*x := by
  have ht : smallPrimes x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    rw [smallPrimes,mem_filter,mem_filter,mem_range,mem_Ioc]
    constructor
    · exact fun h => ⟨⟨h.2.pos,Nat.le_of_lt_succ h.1⟩,h.2⟩
    · exact fun h => ⟨Nat.lt_succ_of_le h.1.2,h.2⟩
  rw [ht]
  apply (Chebyshev.theta_le_log4_mul_x hx).trans
  apply mul_le_mul_of_nonneg_right _ hx
  calc
    _ = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
    _ ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

def band (r : ℕ) := (smallPrimes (exp (r+1))).filter (fun p : ℕ => (r:ℝ) ≤ log p)

theorem band_card (r : ℕ) (hr : 1 ≤ r) :
    ((band r).card:ℝ) * ((r:ℝ)+1) ≤ 4 * exp (r+1) := by
  have ht : (1:ℝ) ≤ r := by exact_mod_cast hr
  calc
    _ = ∑ _p ∈ band r, ((r:ℝ)+1) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ band r, 2 * log p :=
      sum_le_sum (fun p hp => by linarith [(mem_filter.mp hp).2])
    _ ≤ 2 * (2 * exp (r+1)) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply le_trans _ (log_primes (by positivity))
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ =>
        log_nonneg (by exact_mod_cast (mem_smallPrimes.mp hp).1.one_le)
    _ = _ := by ring


/-- The sample size is capped at the number available. If this cap
binds, the inclusion probability is one. -/
def sampleSize (B : ℝ) (d r : ℕ) :=
  min (band r).card (max 1 ⌊B / (10*d*r)⌋₊)

def factor (B : ℝ) (d r : ℕ) := (80*exp 1*d/B) * exp r

theorem sample_size {B : ℝ} {d r : ℕ} (hB : 0 < B) (hd : 1 ≤ d)
    (hr : 1 ≤ r) (hp : B ≤ exp (r+1)) (hne : (band r).Nonempty) :
    let m := sampleSize B d r
    1 ≤ m ∧ m ≤ (band r).card ∧
      (m:ℝ)*(r+1) ≤ r+1+B/d ∧ ((band r).card:ℝ) ≤ factor B d r * m := by
  let x := B / (10*d*r)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hd0 : 0 < (d:ℝ) := by linarith
  have hr0 : 0 < (r:ℝ) := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hx' : x * (r+1) ≤ B/d := by
    unfold x
    field_simp
    linarith
  have hfloor := Nat.floor_le hx.le
  have hu : (↑(max 1 ⌊x⌋₊):ℝ) ≤ 1+x := by
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (by linarith) (by linarith)
  have hl : x ≤ 2 * (↑(max 1 ⌊x⌋₊):ℝ) := by
    rw [Nat.cast_max,Nat.cast_one]
    linarith [Nat.lt_floor_add_one x,le_max_left 1 (⌊x⌋₊:ℝ),le_max_right 1 (⌊x⌋₊:ℝ)]
  refine ⟨le_min (card_pos.mpr hne) (le_max_left _ _),min_le_left _ _,?_,?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (min_le_right _ _)).trans hu) (by positivity : 0 ≤ (r:ℝ)+1))
    linarith
  · have h1 : 1 ≤ factor B d r := by
      rw [factor,div_mul_eq_mul_div,le_div_iff₀ hB,one_mul]
      apply hp.trans
      rw [exp_add]
      nlinarith [mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ exp r * exp 1),
        show 0 < exp r * exp 1 by positivity]
    unfold sampleSize
    rw [Nat.cast_min,mul_min_of_nonneg _ _ (by linarith)]
    refine le_min (le_mul_of_one_le_left (by positivity) h1) ?_
    have hh := band_card r hr
    have hf : ((band r).card:ℝ) * r ≤ 4*exp r*exp 1 := by
      rw [exp_add] at hh
      linarith [Nat.cast_nonneg (α:=ℝ) (band r).card]
    apply le_trans (b:=factor B d r * (x/2))
    · rw [factor,show x = B/(10*d*r) from rfl]
      field_simp
      linarith
    · exact mul_le_mul_of_nonneg_left (by linarith : x/2 ≤ (↑(max 1 ⌊x⌋₊):ℝ)) (by linarith)

end GroupIntersective.Sparse
