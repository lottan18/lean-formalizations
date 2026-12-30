import FunctionFieldSarkozy.Cutoff

/-! Checking the size and first-row claims with the literal cutoff and congruences of §10, Case 2. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Real
open scoped Topology Classical
noncomputable section

def oddCutoff (q ε : ℝ) (N : ℕ) := ⌊log ((q-1)*N/q) / (2*log q) - ε/2⌋₊

theorem oddCutoff_bound {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) {N : ℕ} (hN : 1 < N) :
    q^(oddCutoff q ε N) ≤ √(N:ℝ) := by
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hL := log_pos hN'
  have hQ := log_pos hq
  have hp : 0 < q := by linarith
  have hm := sub_pos.mpr hq
  have hn : (0:ℝ) < N := by linarith
  have h₀ : (q-1)*N/q ≤ N := by rw [div_le_iff₀ hp]; nlinarith
  let x := log ((q-1)*N/q) / (2*log q) - ε/2
  by_cases hx : 0 ≤ x
  · have hr : (oddCutoff q ε N:ℝ) ≤ log N/(2*log q) :=
      (Nat.floor_le hx).trans ((sub_le_self _ (by positivity)).trans
        (div_le_div_of_nonneg_right (log_le_log (by positivity) h₀) (by positivity)))
    apply le_sqrt_of_sq_le
    rw [← log_le_log_iff (by positivity) hn,log_pow, log_pow]
    push_cast
    nlinarith [(le_div_iff₀ (by positivity : 0 < 2*log q)).mp hr]
  · have hzero : oddCutoff q ε N = 0 := Nat.floor_eq_zero.mpr (by change x < 1; linarith)
    rw [hzero,pow_zero]
    exact one_le_sqrt.mpr hN'.le

/-- Even the whole box of possible primes is too small at the printed cutoff.
No positive constant in front of N/log N is attainable with this many binary choices. -/
theorem odd_size_obstruction (K : Type*) [Field K] [Fintype K]
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    let q := (Fintype.card K : ℝ)
    ∀ᶠ N : ℕ in atTop, (2:ℝ)^(J K (oddCutoff q ε N) / 2) < exp (c*N/log N) := by
  let q := (Fintype.card K : ℝ)
  have hq : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp : 0 < q := by linarith
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have ht : Tendsto (fun x : ℝ => log x / √x) atTop (𝓝 0) := by
    simp only [sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop 1,
    (ht.comp tendsto_natCast_atTop_atTop).eventually_lt_const
      (by positivity : 0 < c/(q*log 2))] with N hn hl
  let n := oddCutoff q ε N
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hx : (0:ℝ) < N := by linarith
  have hL := log_pos hN
  have hj : J K n ≤ (Fintype.card K)^(n+1) := by
    rw [← card_box]
    exact card_filter_le _ _
  have hd : (↑(J K n / 2 : ℕ) : ℝ) ≤ √(N:ℝ)*q := by
    calc
      _ ≤ q^(n+1) := by unfold q; exact_mod_cast (Nat.div_le_self _ 2).trans hj
      _ ≤ _ := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right (oddCutoff_bound hq hε hn) hp.le
  change log (N:ℝ)/√(N:ℝ) < c/(q*log 2) at hl
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hl
  rw [← exp_log (by norm_num : (0:ℝ) < 2),← exp_nat_mul,exp_lt_exp,lt_div_iff₀ hL]
  calc
    _ ≤ √(N:ℝ)*q*log 2*log N := by gcongr
    _ = log N*(q*log 2)*√(N:ℝ) := by ring
    _ < c*√(N:ℝ)*√(N:ℝ) := mul_lt_mul_of_pos_right hl (by positivity)
    _ = _ := by rw [mul_assoc,mul_self_sqrt hx.le]

/-- Two distinct degree-one primes, and a valid least-degree first row
whose shift is itself irreducible. -/
theorem odd_first_row (K : Type*) [Field K] (h : ringChar K ≠ 2) :
    ∃ p q f : K[X], p ≠ q ∧ p.Monic ∧ q.Monic ∧ Irreducible p ∧ Irreducible q ∧
      p.natDegree = 1 ∧ q.natDegree = 1 ∧ f.Monic ∧ p ∣ f + 1 ∧ q ∣ f - 1 ∧
      (∀ g : K[X], g.Monic → p ∣ g + 1 → q ∣ g - 1 → f.natDegree ≤ g.natDegree) ∧
      Irreducible (f + 1) := by
  have ht : (2:K) ≠ 0 := by
    intro he
    exact h (ringChar.eq_iff.mpr ((CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa)))
  have ht' : (2:K[X]) ≠ 0 := by
    simpa only [map_ofNat] using (show C (2:K) ≠ 0 by simp [ht])
  refine ⟨X,X - C 2,X - 1,?_,monic_X,monic_X_sub_C 2,irreducible_X,irreducible_X_sub_C 2,
    natDegree_X,natDegree_X_sub_C 2,by simpa using (monic_X_sub_C (1:K)),by simp,?_,?_,by simpa using (irreducible_X (R:=K))⟩
  · simpa [eq_sub_iff_add_eq] using ht
  · rw [map_ofNat,show (X:K[X])-1-1 = X-2 by ring]
  · intro g hg hp _
    rw [show (X-1:K[X]).natDegree = 1 by simpa using (natDegree_X_sub_C (1:K))]
    apply hg.natDegree_pos.mpr
    intro he
    rw [he,one_add_one_eq_two] at hp
    exact not_dvd_of_natDegree_lt ht' (by simp) hp

end
end FunctionFieldSarkozy.Paper
