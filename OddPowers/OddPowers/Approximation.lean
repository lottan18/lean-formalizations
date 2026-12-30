import OddPowers.Residues
import OddPowers.Sector

/-! Combining the complete periods, the integral and the exponentially
small tail to obtain the major arc lower bound. -/
noncomputable section
open Finset CircleMethod
namespace OddPowers

variable {k M q L s : ℕ} {a : ℤ} {z : ℂ} {ρ α β B : ℝ}

lemma remove_tail (hk : 0 < k) (hM : 1 ≤ M) (ht : Tail k M ρ)
    {P : ℕ} (hP : M < P) (hP' : P ≤ M+M) :
    ‖weighted k M ρ α -
      ∑ i ∈ range P, term k β i * kernel k (parameter ρ (α-β)) i‖ ≤ 2 := by
  let f (i : ℕ) := term k α i * (Real.exp (-ρ*(i:ℝ)^k):ℂ)
  have he : (∑ i ∈ range P, term k β i * kernel k (parameter ρ (α-β)) i) =
      ∑ i ∈ range P, f i := sum_congr rfl fun i _ => (term_factor k ρ α β i).symm
  let n := P - (M+1)
  have hn : n ≤ M := by unfold n; omega
  have hs : P = M+1+n := by unfold n; omega
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast hM
  have hb (i : ℕ) (_ : i ∈ range n) : ‖f (M+1+i)‖ ≤ (M:ℝ)⁻¹ := by
    simp only [f,term,norm_mul,norm_stdExp,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have hi : (M:ℝ) ≤ ((M+1+i:ℕ):ℝ) := by exact_mod_cast (by omega : M ≤ M+1+i)
    apply (ht _ hi).trans
    apply le_trans (Real.rpow_le_rpow_of_nonpos hM0 hi (by norm_num : (-2:ℝ) ≤ 0))
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) (by norm_num)
  have hx : ‖∑ i ∈ range n, f (M+1+i)‖ ≤ 1 := by
    apply (norm_sum_le _ _).trans ((sum_le_sum hb).trans ?_)
    rw [sum_const,card_range,nsmul_eq_mul,← div_eq_mul_inv,div_le_one hM0]
    exact_mod_cast hn
  have hw : weighted k M ρ α = ∑ i ∈ range M, f (i+1) := by
    simp only [weighted,f,Nat.cast_succ]
  have hf : f 0 = 1 := by simp [f,term,hk.ne',stdExp_zero]
  rw [he,hw,hs,sum_range_add,sum_range_succ',hf,add_assoc,sub_add_cancel_left,norm_neg]
  exact (norm_add_le _ _).trans ((add_le_add (norm_one (α:=ℂ)).le hx).trans (by norm_num))

theorem major_approx [NeZero q] (hk : 0 < k) (hρ : 0 < ρ) (hM : 1 ≤ M)
    (ht : Tail k M ρ) (hq : q ≤ M)
    (h : ‖parameter ρ (α-a/q)‖ * step k q (3*M) ≤ 1/8)
    (hB0 : 1 ≤ B) (hB : ∀ n ≤ q, ‖partialSum (term k (a/q)) n‖ ≤ B) :
    ‖weighted k M ρ α - complete k q a / q * model k (parameter ρ (α-a/q))‖ ≤ 23 * B := by
  let z := parameter ρ (α-a/q)
  let L := M/q+1
  have hq0 := NeZero.pos q
  have hT : M < q*L := by
    unfold L
    rw [Nat.mul_succ]
    have h1 := Nat.mod_add_div M q
    have h2 := Nat.mod_lt M hq0
    omega
  have hT' : q*L ≤ M+q := by
    unfold L
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hU : (q:ℝ)*L+q ≤ 3*M := by exact_mod_cast (by omega : q*L+q ≤ 3*M)
  have hu : ‖z‖ * step k q (q*L+q) ≤ 1/8 :=
    le_trans (mul_le_mul_of_nonneg_left (step_mono (by positivity) (by positivity) hU)
      (norm_nonneg _)) h
  have hz : z.re = ρ := parameter_re _ _
  have hp := sum_periods hk (show 0 < z.re by rwa [hz]) hM
    (show (M:ℝ) ≤ (q:ℝ)*L by exact_mod_cast hT.le) (by rwa [hz]) hu hB
  have hd := remove_tail (α:=α) (β:=(a:ℝ)/q) hk hM ht hT (by omega)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hd hp).trans (by linarith))

theorem major_sector (ho : Odd k) (he : Even s) (hs : s < k) [NeZero q]
    (a : ℤ) (hz : 0 < z.re) :
    margin k s * ‖complete k q a / q * model k z‖^s ≤
    ((complete k q a / q * model k z)^s).re := by
  have h := model_sector he hs hz ((complete k q a).re / q)
  rw [Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.conj_eq_iff_re.mp (complete_real a ho)] at h
  exact h

end OddPowers
