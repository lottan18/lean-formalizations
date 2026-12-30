import FunctionFieldSarkozy.Paired

/-! The lower bound of Theorem 1 after the local correction in Case 2. -/
namespace FunctionFieldSarkozy
open Paper Correction Polynomial Finset Filter Real
open scoped Topology
noncomputable section

theorem Correction.theorem_1_lower_odd (K : Type*) [Field K] [Fintype K] (h : ringChar K ≠ 2) :
    Lower K := by
  intro ε hε
  let q := (Fintype.card K : ℝ)
  have hq : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp : 0 < q := by linarith
  have hQ := log_pos hq
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  let δ := min (ε/(3*log 2)) (1/4)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hc : 2*(gamma K * log 2 - ε) + ε ≤ log 2 * ((1-δ)/(1+δ)) := by
    have hh := (le_div_iff₀ (by positivity : 0 < 3*log 2)).mp
      (show δ ≤ ε/(3*log 2) from min_le_left _ _)
    rw [gamma,if_neg h,← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith
  have ht : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [budget K hδ hd,eventually_gt_atTop 1,
    (ht.comp tendsto_natCast_atTop_atTop).eventually_lt_const
      (show 0 < ε*log q/(q*log 2) by positivity)] with N hN hN' hfloor
  obtain ⟨_,hs,hdg,hsz⟩ := hN
  let n := cutoff q δ N
  obtain ⟨A,ha,hf,he⟩ := paired_set (orderedPrimes K n) hs hdg
  refine ⟨A,ha,hf,?_⟩
  have hL := log_pos (show (1:ℝ) < N by exact_mod_cast hN')
  have hNp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let M := J K n / 2
  have hJ : (J K n:ℝ) ≤ 2*M+1 := by unfold M; exact_mod_cast (by omega : J K n ≤ 2*(J K n/2)+1)
  change log (N:ℝ)/N < ε*log q/(q*log 2) at hfloor
  rw [div_lt_div_iff₀ hNp (by positivity)] at hfloor
  have hh : (2*(gamma K*log 2 - ε)+ε)*N*log q ≤ log 2 * (q*(2*M+1)*log N) := by
    calc
      _ ≤ log 2 * ((1-δ)/(1+δ)) * N * log q := by gcongr
      _ = log 2 * (((1-δ)/(1+δ)) * N * log q) := by ring
      _ ≤ log 2 * (q*J K n*log N) := mul_le_mul_of_nonneg_left hsz h₂.le
      _ ≤ _ := by gcongr
  rw [he,Nat.cast_pow,Nat.cast_ofNat]
  apply le_trans _ (show exp ((M:ℝ)*log 2) ≤ 2^M by
    rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)])
  rw [exp_le_exp,div_le_iff₀ (by positivity)]
  change (gamma K*log 2 - ε)*N*log q ≤ (M:ℝ)*log 2*(q*log N)
  linarith

/-- Theorem 1, lower bound in both characteristics. -/
theorem theorem_1_lower (K : Type*) [Field K] [Fintype K] : Lower K := by
  by_cases h : ringChar K = 2
  · exact theorem_1_lower_char_two K h
  · exact theorem_1_lower_odd K h

end
end FunctionFieldSarkozy
