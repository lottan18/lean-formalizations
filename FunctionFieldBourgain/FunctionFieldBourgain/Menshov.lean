import FunctionFieldBourgain.Oscillation
import Mathlib.Algebra.Order.Chebyshev

/-! Section 10. The dyadic Rademacher–Menshov bound for increasing
projections. Plancherel enters through the disjoint-shell inequality. -/
noncomputable section
namespace FunctionFieldBourgain
open Finset
open scoped ENNReal

theorem tsum_fin_sum {ι G : Type*} (s : Finset ι) (f : ι → G → ℝ≥0∞) :
    ∑' x, ∑ i ∈ s, f i x = ∑ i ∈ s, ∑' x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp_rw [sum_insert hi,ENNReal.tsum_add,ih]

def mass {G : Type*} (g : G → ℂ) := ∑' x, ‖g x‖ₑ ^ 2

theorem cauchy_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ₑ^2 ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, ‖f i‖ₑ^2 := by
  have h := ENNReal.ofReal_le_ofReal
    ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2).trans sq_sum_le_card_mul_sum_sq)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (by intros; positivity)] at h
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using h

def dyad (n i : ℕ) := (n / 2^i) * 2^i

theorem dyad_step (n i : ℕ) :
    dyad n i = dyad n (i+1) ∨
    ∃ d, dyad n (i+1) = d * 2^i ∧ dyad n i = (d+1)*2^i := by
  let a := n / 2^i
  have hh : dyad n (i+1) = (a/2*2)*2^i := by
    rw [dyad,pow_succ,← Nat.div_div_eq_div_mul]
    unfold a
    ring
  rw [hh]
  have h : dyad n i = a * 2^i := rfl
  rw [h]
  have ha := Nat.div_add_mod' a 2
  rcases Nat.mod_two_eq_zero_or_one a with h₀|h₁
  · left; rw [show a/2*2 = a by omega]
  · right; exact ⟨_,rfl,congrArg (· * 2^i) (show a = a/2*2+1 by omega)⟩

theorem dyadic_bound (P : ℕ → ℂ) (hz : P 0 = 0) {M n : ℕ} (hn : n ≤ 2^M) :
    ‖P n‖ₑ^2 ≤ ((M+1:ℕ) : ℝ≥0∞) * ∑ i ∈ range (M+1),
      ∑ d ∈ range (2^(M-i)), ‖P ((d+1)*2^i) - P (d*2^i)‖ₑ^2 := by
  let V (i : ℕ) := P (dyad n i)
  let W (i : ℕ) := V i - V (i+1)
  have he : ∑ i ∈ range (M+1), W i = P n := by
    have ht : n < 2^(M+1) := hn.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))
    unfold W
    rw [sum_range_sub' V]
    simp [V,dyad,Nat.div_eq_of_lt ht,hz]
  have hh := cauchy_sum (range (M+1)) W
  rw [he,card_range] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro i hi
  rcases dyad_step n i with hd|⟨d,hd₁,hd₂⟩
  · simp [W,V,hd]
  have hb : d ∈ range (2^(M-i)) := by
    have ht : (d+1)*2^i ≤ 2^(M-i)*2^i := by
      rw [← hd₂,← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))]
      exact (Nat.div_mul_le_self _ _).trans hn
    exact mem_range.mpr (Nat.le_of_mul_le_mul_right ht (by positivity))
  unfold W V
  rw [hd₁,hd₂]
  exact single_le_sum (f:=fun d => ‖P ((d+1)*2^i) - P (d*2^i)‖ₑ^2)
    (fun _ _ => by positivity) hb

/-- The pointwise disjoint-shell estimate after Plancherel has this
telescoping form. It applies unchanged when two consecutive sets agree. -/
theorem shell_sum {L : ℕ} {f g : ℕ → ℝ≥0∞}
    (h : ∀ n, f n + g n ≤ g (n+1)) : ∑ n ∈ range L, f n ≤ g L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ,add_comm]
    exact (add_le_add_right ih _).trans (h _)

theorem rademacher_menshov {G : Type*} (P : ℕ → G → ℂ)
    (hz : P 0 = 0) {C : ℝ≥0∞} (hc : ∀ n, mass (P n) ≤ C)
    (hd : ∀ m n, m ≤ n → mass (P n - P m) + mass (P m) ≤ mass (P n)) (M : ℕ) :
    (∑' x, ⨆ n : ℕ, ⨆ _ : n ≤ 2^M, ‖P n x‖ₑ^2) ≤ ((M+1:ℕ) : ℝ≥0∞)^2 * C := by
  let A (i d : ℕ) := P ((d+1)*2^i) - P (d*2^i)
  let B (i : ℕ) (x : G) := ∑ d ∈ range (2^(M-i)), ‖A i d x‖ₑ^2
  have hb (i : ℕ) : ∑' x, B i x ≤ C := by
    unfold B
    rw [tsum_fin_sum _ (fun d x => ‖A i d x‖ₑ^2)]
    apply le_trans _ (hc (2^(M-i)*2^i))
    exact shell_sum (f:=fun d => mass (A i d)) (g:=fun d => mass (P (d*2^i)))
      fun d => hd _ _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hp (x : G) : (⨆ n : ℕ, ⨆ _ : n ≤ 2^M, ‖P n x‖ₑ^2) ≤
      ((M+1:ℕ) : ℝ≥0∞) * ∑ i ∈ range (M+1), B i x := by
    exact iSup₂_le fun n hn => dyadic_bound (fun n => P n x) (by simp [hz]) hn
  apply (ENNReal.tsum_le_tsum hp).trans
  rw [ENNReal.tsum_mul_left,tsum_fin_sum _ B,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sum_le_sum (fun i (_ : i ∈ range (M+1)) => hb i)).trans
  rw [sum_const,card_range,nsmul_eq_mul]

end FunctionFieldBourgain
