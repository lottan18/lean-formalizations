import Progressions.Sieve
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A polylogarithmic moment estimate for the endpoint terms in PET.
Each divisor pair contributes a single term to a rectangular sum. -/
open Finset Real
noncomputable section
namespace Progressions.Divisor

def τ (n : ℕ) : ℝ := n.divisors.card

theorem submul (a b : ℕ) : τ (a*b) ≤ τ a * τ b := by
  unfold τ
  rw [← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr
  apply card_le_card_of_surjOn (fun p : ℕ × ℕ => p.1*p.2)
  intro d hd
  obtain ⟨hd,h⟩ := Nat.mem_divisors.mp hd
  obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd
  exact ⟨(x,y),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hx,left_ne_zero_of_mul h⟩,
    Nat.mem_divisors.mpr ⟨hy,right_ne_zero_of_mul h⟩⟩,rfl⟩

def weight (k n : ℕ) := τ n ^ k / n

theorem nn (k n : ℕ) : 0 ≤ weight k n := by unfold weight τ;positivity

theorem split (n k : ℕ) :
    weight (k+1) n ≤ ∑ p ∈ n.divisorsAntidiagonal, weight k p.1 * weight k p.2 := by
  have he : weight (k+1) n = ∑ _ ∈ n.divisorsAntidiagonal, weight k n := by
    rw [Nat.sum_divisorsAntidiagonal (fun _ _ => weight k n),sum_const,nsmul_eq_mul]
    unfold weight τ
    rw [pow_succ]
    ring
  rw [he]
  apply sum_le_sum
  intro p hp
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1]
  unfold weight
  rw [Nat.cast_mul,div_mul_div_comm,← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by unfold τ;positivity) (submul _ _) _)
    (by positivity)

def T (k N : ℕ) := ∑ n ∈ Icc 1 N, weight k n

theorem square (k N : ℕ) : T (k+1) N ≤ T k N ^ 2 := by
  let S := Icc 1 N
  have hd : (S : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro p hp hq
    exact hab ((Nat.mem_divisorsAntidiagonal.mp hp).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hq).1)
  have hs : S.biUnion Nat.divisorsAntidiagonal ⊆ S ×ˢ S := by
    intro p hp
    obtain ⟨n,hn,hp⟩ := mem_biUnion.mp hp
    obtain ⟨he,hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have h : p.1*p.2 ≠ 0 := he.symm ▸ hne
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    have ht : p.1*p.2 ≤ N := he.le.trans (mem_Icc.mp hn).2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,
      (Nat.le_mul_of_pos_right _ (by omega)).trans ht⟩,mem_Icc.mpr ⟨by omega,
      (Nat.le_mul_of_pos_left _ (by omega)).trans ht⟩⟩
  let f := fun p : ℕ × ℕ => weight k p.1 * weight k p.2
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ n.divisorsAntidiagonal, f p := sum_le_sum fun n _ => split n k
    _ = ∑ p ∈ S.biUnion Nat.divisorsAntidiagonal, f p := (sum_biUnion hd).symm
    _ ≤ ∑ p ∈ S ×ˢ S, f p := sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => mul_nonneg (nn _ _) (nn _ _))
    _ = _ := by rw [sum_product,sq];simp [S,f,T,sum_mul,mul_sum];rw [sum_comm]

theorem harmonic_bound (k N : ℕ) : T k N ≤ (1 + log N)^(2^k) := by
  induction k with
  | zero =>
    simpa [T,weight,harmonic_eq_sum_Icc] using harmonic_le_one_add_log N
  | succ k ih =>
    rw [pow_succ,pow_mul]
    exact (square _ _).trans (pow_le_pow_left₀ (sum_nonneg (fun _ _ => nn _ _)) ih 2)

theorem moments (k N : ℕ) :
    ∑ n ∈ Icc 1 N, τ n ^ k ≤ N * (1 + log N)^(2^k) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_bound k N) (Nat.cast_nonneg _))
  rw [T,mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨hp,hu⟩ := mem_Icc.mp hn
  have hn' : 0 < (n:ℝ) := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (nn k n))
  rw [weight,mul_div_cancel₀ _ hn'.ne']

end Progressions.Divisor
