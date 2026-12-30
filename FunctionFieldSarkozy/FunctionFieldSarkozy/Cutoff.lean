import FunctionFieldSarkozy.Binary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Section 10, Case 1. Passing to N with the displayed floor cutoff. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Real
open scoped Topology
noncomputable section

/-- Section 10 cutoff with the free small parameter set to log(1+δ)/log q. -/
def cutoff (q δ : ℝ) (N : ℕ) := ⌊log ((q-1)*N/(q*(1+δ))) / log q⌋₊

theorem cutoff_eq {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) {N : ℕ} (hN : 0 < N) :
    cutoff q δ N = ⌊log ((q-1)*N/q) / log q - log (1+δ) / log q⌋₊ := by
  have hp : 0 < q := by linarith
  have hm := sub_pos.mpr hq
  rw [cutoff,← div_div,log_div (by positivity) (by positivity),sub_div]

theorem budget (K : Type*) [Field K] [Fintype K] {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1/2) :
    let q := (Fintype.card K : ℝ)
    ∀ᶠ N : ℕ in atTop, let n := cutoff q δ N
      3 ≤ n ∧ 3*n < degreeMass K n ∧ degreeMass K n + J K n ≤ N ∧
      ((1-δ)/(1+δ))*N*log q ≤ q*J K n*log N := by
  let q := (Fintype.card K : ℝ)
  have hq : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp : 0 < q := by linarith
  have hQ := log_pos hq
  have hm := sub_pos.mpr hq
  let x := fun N : ℕ => (q-1)*N/(q*(1+δ))
  have hx : Tendsto x atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hm).atTop_div_const (by positivity)
  have ht : Tendsto (cutoff q δ) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_log_atTop.comp hx).atTop_div_const hQ)
  filter_upwards [ht.eventually (growth K hδ hd),ht.eventually_ge_atTop 3,
      hx.eventually_ge_atTop 1,eventually_gt_atTop 1] with N hg hn hxN hN
  let n := cutoff q δ N
  have hxpos : 0 < x N := by linarith
  have hNp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hxx : x N ≤ N := by
    rw [show x N = _ from rfl,div_le_iff₀ (by positivity)]
    nlinarith [show 0 ≤ (N:ℝ)*q*δ by positivity]
  have hl : (n:ℝ)*log q ≤ log (x N) :=
    (le_div_iff₀ hQ).mp (Nat.floor_le (div_nonneg (log_nonneg hxN) hQ.le))
  have hu : log (x N) < ((n:ℝ)+1)*log q :=
    (div_lt_iff₀ hQ).mp (Nat.lt_floor_add_one _)
  have hsmall : q^n ≤ x N :=
    (log_le_log_iff (by positivity) hxpos).mp (by rwa [log_pow])
  have hbig : x N ≤ q^(n+1) :=
    (log_le_log_iff hxpos (by positivity)).mp (by rw [log_pow,Nat.cast_add,Nat.cast_one]; exact hu.le)
  obtain ⟨hs,hcost,hj⟩ := hg
  refine ⟨hn,hs,?_,?_⟩
  · have H : (q-1)*(degreeMass K n + (J K n : ℝ)) ≤ (q-1)*N := by
      calc
        _ ≤ (1+δ)*q^(n+1) := hcost
        _ = q^n*(q*(1+δ)) := by rw [pow_succ]; ring
        _ ≤ _ := (le_div_iff₀ (by positivity)).mp hsmall
    exact_mod_cast le_of_mul_le_mul_left H hm
  · have hJ : ((1-δ)/(1+δ))*N ≤ q*((n:ℝ)*J K n) := by
      apply le_of_mul_le_mul_left _ hm
      calc
        _ = q*((1-δ)*x N) := by unfold x; field_simp
        _ ≤ q*((1-δ)*q^(n+1)) := by gcongr; linarith
        _ ≤ q*((q-1)*((n:ℝ)*J K n)) := mul_le_mul_of_nonneg_left hj hp.le
        _ = _ := by ring
    calc
      _ ≤ q*((n:ℝ)*J K n)*log q := mul_le_mul_of_nonneg_right hJ hQ.le
      _ = q*J K n*((n:ℝ)*log q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hl.trans (log_le_log hxpos hxx)) (by positivity)

/-- Theorem 1, lower bound for characteristic two. -/
theorem theorem_1_lower_char_two (K : Type*) [Field K] [Fintype K] (h : ringChar K = 2) :
    Lower K := by
  let : CharP K 2 := ringChar.eq_iff.mp h
  intro ε hε
  let q := (Fintype.card K : ℝ)
  have hq : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp : 0 < q := by linarith
  have hQ := log_pos hq
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  let δ := min (ε/(3*log 2)) (1/4)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hc : gamma K * log 2 - ε ≤ log 2 * ((1-δ)/(1+δ)) := by
    have hh := (le_div_iff₀ (by positivity : 0 < 3*log 2)).mp
      (show δ ≤ ε/(3*log 2) from min_le_left _ _)
    rw [gamma,if_pos h,← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith
  filter_upwards [budget K hδ hd,eventually_gt_atTop 1] with N hN hN'
  obtain ⟨_,hs,hdg,hsz⟩ := hN
  let n := cutoff q δ N
  obtain ⟨A,ha,hf,he⟩ := binary_set (orderedPrimes K n) (by unfold n q; omega) hdg
  refine ⟨A,ha,hf,?_⟩
  have hL := log_pos (show (1:ℝ) < N by exact_mod_cast hN')
  rw [he,Nat.cast_pow,Nat.cast_ofNat,← exp_log (by norm_num : (0:ℝ) < 2),← exp_nat_mul]
  apply exp_le_exp.mpr
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ log 2 * ((1-δ)/(1+δ)) * N * log q := by
      rw [exp_log (by norm_num : (0:ℝ) < 2)]
      gcongr
    _ = log 2 * (((1-δ)/(1+δ)) * N * log q) := by ring
    _ ≤ log 2 * (q*J K n*log N) := mul_le_mul_of_nonneg_left hsz h₂.le
    _ = _ := by ring

end
end FunctionFieldSarkozy.Paper
