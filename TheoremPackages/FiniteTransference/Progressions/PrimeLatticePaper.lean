import Progressions.Reduction
import Mathlib.NumberTheory.Chebyshev

/-! Lott, Magyar, Petridis and Pintz, Theorem 1, with the strict polylogarithmic
step bound. The sieve approximation and recurrence are explicit inputs. -/
open Filter Finset Real Polynomial
noncomputable section
namespace Progressions.Lattice

theorem box_card (d n : ℕ) : (primeBox d n).card = (Nat.primeCounting n)^d := by
  have he : primeBox d n = Fintype.piFinset (fun _ : Fin d => Nat.primesLE n) := by
    ext v
    rw [mem_primeBox,Fintype.mem_piFinset]
    simp only [Nat.mem_primesLE,forall_and,and_comm]
  rw [he,Fintype.card_piFinset_const,Nat.primesLE_card_eq_primeCounting]

theorem prime_density (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (log 2 / 2)^d * volume d d n ≤ (primeBox d n).card := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_ge_atTop 2,log_small 1 (by norm_num : (0:ℝ)<1)
    (by positivity : 0 < log 2 / 4)] with n hn hx
  rw [rpow_one,pow_one] at hx
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl' : 0 < log n := log_pos (by linarith)
  have hh := log_le_log (by positivity : (0:ℝ) < (n:ℝ)+1)
    (by nlinarith : (n:ℝ)+1 ≤ (n:ℝ)^2)
  rw [log_pow] at hh
  norm_num at hh
  have he : log 2 / 2 * ((n:ℝ) / log n) ≤ Nat.primeCounting n := by
    apply le_trans _ (Chebyshev.pi_ge n)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hl'.le
    linarith
  rw [box_card,Nat.cast_pow,volume,← div_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) he d

def DenseInput : Prop :=
  ∀ d : ℕ, 0 < d → ∀ k : ℕ, ∀ Q : Family d k,
    Vanishes Q → generalPosition Q → Function.Injective Q → Recurrence Q

def SieveInput : Prop :=
  ∀ d : ℕ, 0 < d → ∀ k : ℕ, ∀ Q : Family d k,
    Vanishes Q → generalPosition Q → Function.Injective Q →
    TransferInput Q {0} (1/10) (1/2)

theorem theorem_1_of_inputs (hr : DenseInput) (ht : SieveInput) : latticeTheorem := by
  intro d hd l P v hp hg
  have hv : Vanishes (vectorFamily P v) := by
    intro j i
    simp [vectorFamily,hp]
  have hh : Sparse (vectorFamily P v) {0} (1/2) :=
    sparse_dedup hv hg (fun k Q hQ hq hi => sparse_of_inputs
      (by norm_num : (0:ℝ)<1/10) (by norm_num) (by norm_num) hQ
      (hr d hd k Q hQ hq hi) (ht d hd k Q hQ hq hi))
  obtain ⟨L,hL,h⟩ := hh
  refine ⟨L,hL,fun δ hδ => ?_⟩
  have hc := log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [h (δ*(log 2/2)^d) (by positivity),prime_density d] with n h₁ h₂
  intro A ha hs
  apply h₁ A (fun z hz => ((mem_primeBox z).mp (ha hz)).2) (prime_support ha)
  simp only [exponent,card_singleton,one_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₂ hδ.le).trans hs

end Progressions.Lattice
