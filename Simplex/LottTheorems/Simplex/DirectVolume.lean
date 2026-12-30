import LottTheorems.Simplex.DirectComplete
import LottTheorems.Simplex.DirectChains

/-! The powers of the frame size and the two prescribed heights. -/
namespace LottTheorems.Simplex
open Finset
open scoped Classical
noncomputable section

theorem directCap_prod {r s n : ℕ} {H J : ℝ} (hr : 0 < r) (hs : r < s) (hn : s < n)
    (hh : 1 ≤ H) (hj : 1 ≤ J) :
    (∏ i ∈ range n, (directCap r s n H J i)^2) =
      Real.exp (2*(n:ℝ)^3) * H^s * J^(n-r) := by
  let f := directProfile r s n (Real.log H) (Real.log J)
  have h₁ := Real.log_nonneg hh
  have h₂ := Real.log_nonneg hj
  have he (i) (hi : i ∈ range n) :
      directCap r s n H J i = Real.exp ((n:ℝ)^2 + f i) := by
    have hp : 0 ≤ f i := by
      unfold f directProfile
      split
      · exact directLine_nonneg le_rfl h₁ (by omega) (by omega)
      split
      · exact directLine_nonneg h₁ h₂ (by omega) (by omega)
      · exact directLine_nonneg h₂ le_rfl (by omega) (mem_range.mp hi).le
    exact congrArg Real.exp (congrArg ((n:ℝ)^2 + ·) (max_eq_right hp))
  rw [prod_pow, prod_congr rfl he,← Real.exp_sum,sum_add_distrib, sum_const,
    card_range,nsmul_eq_mul, ← Real.exp_nat_mul]
  have he' : (↑(2:ℕ):ℝ) * ((n:ℝ)*(n:ℝ)^2 + ∑ i ∈ range n, f i) =
      2*(n:ℝ)^3 + (s:ℝ)*Real.log H + (↑(n-r:ℕ):ℝ)*Real.log J := by
    rw [Nat.cast_sub (by omega : r ≤ n)]
    push_cast
    linarith only [show 2 * ∑ i ∈ range n, f i = _ from
      directProfile_sum hr hs hn (Real.log H) (Real.log J)]
  rw [he', Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_log (zero_lt_one.trans_le hh), Real.exp_log (zero_lt_one.trans_le hj)]

def directTotalCost (n : ℕ) (B : ℝ) :=
  directChainCost n n * B^(n*n) * Real.exp (2*(n:ℝ)^3)

theorem directTotalCost_pos (n : ℕ) {B : ℝ} (hb : 1 ≤ B) : 0 < directTotalCost n B :=
  mul_pos (mul_pos (directChainCost_pos n n) (pow_pos (zero_lt_one.trans_le hb) _))
    (Real.exp_pos _)

theorem directTotalCost_eq {r s n : ℕ} {H J : ℝ} (hr : 0 < r) (hs : r < s) (hn : s < n)
    (hh : 1 ≤ H) (hj : 1 ≤ J) (B M : ℝ) :
    directChainCost n n * (∏ i ∈ range n, ((B*M)^i * directCap r s n H J i)^2) *
      ((B*M)^n)^(n-n+1) =
      M^(n*n) * (directTotalCost n B * H^s * J^(n-r)) := by
  have he : ((∏ i ∈ range n, ((B*M)^i)^2) * (B*M)^n) = (B*M)^(n*n) := by
    rw [prod_pow, prod_pow_eq_pow_sum,← pow_mul, sum_range_id_mul_two,← pow_add]
    rw [show n*(n-1)+n = n*n by cases n <;> simp [Nat.mul_succ]]
  simp only [mul_pow _ _ 2, prod_mul_distrib,Nat.sub_self,Nat.zero_add,pow_one]
  rw [directCap_prod hr hs hn hh hj]
  unfold directTotalCost
  conv_rhs => rw [show M^(n*n)*(directChainCost n n*B^(n*n)*Real.exp (2*(n:ℝ)^3)*H^s*J^(n-r)) =
      directChainCost n n*((B*M)^(n*n))*(Real.exp (2*(n:ℝ)^3)*H^s*J^(n-r)) by rw [mul_pow]; ring]
  rw [← he]
  ring

end
end LottTheorems.Simplex
