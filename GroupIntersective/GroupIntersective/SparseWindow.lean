import GroupIntersective.SparseSum

/-! The uniform ranges in §12. In particular, the comparison
log X ≫ L^(2+ε) follows from (12.1), with room to absorb all constants.
Only ε in (0,6) is needed, as in the Euler product (12.3). -/
noncomputable section
open Real Finset Filter
namespace GroupIntersective.Sparse

structure Window (k : ℕ) (ε C α X : ℝ) : Prop where
  he : 0 < ε
  he' : ε < 6
  hC : 1 ≤ C
  ha : 0 < α
  ha' : α ≤ 1/10
  hx : 1 ≤ X
  hL : 1 ≤ loss α
  hC' : log C ≤ loss α
  hB : 4*loss α ≤ (loss α)^(1+ε)
  hb : 512 ≤ log ((loss α)^(1+ε))
  big : 1000*((k:ℝ)+1)*(loss α)^(1+ε)*loss α ≤ log X

variable {ε C α X : ℝ} {k : ℕ}

theorem eventually_window (k : ℕ) (he : 0 < ε) (he' : ε < 6) (hC : 1 ≤ C)
    (P : ℝ → Prop) (hP : ∀ᶠ L : ℝ in atTop, P L) :
    ∃ c : ℝ, 0 < c ∧ c < 1/10 ∧ ∀ᶠ X : ℝ in atTop, ∀ α : ℝ,
      exp (-c * F ε X) < α → α ≤ c → Window k ε C α X ∧ P (loss α) := by
  have hl : ∀ᶠ L : ℝ in atTop, 4*L ≤ L^(1+ε) := by
    filter_upwards [eventually_gt_atTop 0,(tendsto_rpow_atTop he).eventually_ge_atTop 4]
      with L hp h
    rw [Real.rpow_add hp,rpow_one,mul_comm]
    exact mul_le_mul_of_nonneg_left h hp.le
  have hb := (tendsto_log_atTop.comp
    (tendsto_rpow_atTop (show 0 < 1+ε by positivity))).eventually_ge_atTop 512
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp
    ((((hP.and hl).and hb).and (eventually_ge_atTop 1)).and (eventually_ge_atTop (log C)))
  let c := min (1/20) (exp (-L₀))
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < 1/10 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨c,hc,hc',?_⟩
  have hr : 0 < 1 - modulusExponent ε := by
    rw [modulusExponent_eq he]
    linarith [(exponent_bounds he).2]
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop hr).comp tendsto_log_atTop).eventually_ge_atTop
      (1000*((k:ℝ)+1))] with X hx hx' hk
  intro α ha hu
  have ha0 := (exp_pos _).trans ha
  have heq : loss α = -log α := by rw [loss,one_div,log_inv]
  have hsmall := log_le_log ha0 (hu.trans (min_le_right _ _))
  rw [log_exp] at hsmall
  obtain ⟨⟨⟨⟨hPL,hl'⟩,hb'⟩,hL⟩,hC'⟩ := hL₀ (loss α) (by linarith)
  refine ⟨⟨he,he',hC,ha0,hu.trans hc'.le,hx,hL,hC',hl',hb',?_⟩,hPL⟩
  have hh := log_le_log (exp_pos _) ha.le
  rw [log_exp] at hh
  have hF : 0 < F ε X := Real.rpow_pos_of_pos hx' _
  have hle : loss α ≤ F ε X := by nlinarith
  calc
    _ ≤ 1000*((k:ℝ)+1)*(F ε X)^(1+ε)*F ε X := by
      have hL0 : 0 < loss α := by linarith
      gcongr
    _ = 1000*((k:ℝ)+1)*(log X)^(modulusExponent ε) := by
      rw [F,← Real.rpow_mul hx'.le,exponent_mul he,modulusExponent_eq he,
        Real.rpow_add hx',mul_assoc (1000*((k:ℝ)+1))]
    _ ≤ (log X)^(1-modulusExponent ε)*(log X)^(modulusExponent ε) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by rw [← Real.rpow_add hx',sub_add_cancel,rpow_one]

namespace Window

variable (w : Window k ε C α X)
include w

theorem log_arc : log (arcCount (ε/6) C α) ≤ 4*loss α := by
  rw [arcCount,log_mul (by linarith [w.hC]) (by have := w.ha; positivity),log_rpow w.ha]
  have heq : loss α = -log α := by rw [loss,one_div,log_inv]
  nlinarith [w.hC',w.he',w.hL]

theorem arc_pos : 0 < arcCount (ε/6) C α :=
  mul_pos (by linarith [w.hC]) (Real.rpow_pos_of_pos w.ha _)

theorem band_size : exp 1 ≤ (loss α)^(1+ε) := by
  have hp := le_trans (show (0:ℝ)<4*loss α by linarith [w.hL]).le w.hB
  exact (le_log_iff_exp_le (by linarith [w.hL,w.hB])).mp (by linarith [w.hb])

theorem ample : 1000*(loss α)^(1+ε)*loss α ≤ log X := by
  apply le_trans _ w.big
  have hL : 0 < loss α := by linarith [w.hL]
  gcongr
  linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem spare : 1000*(loss α)^(1+ε) ≤ log X :=
  (le_mul_of_one_le_right (by have := w.hB; linarith [w.hL]) w.hL).trans w.ample

theorem degree_le {d t : ℕ} {z : ℕ × ℕ}
    (hz : InClass (arcCount (ε/6) C α) ((loss α)^(1+ε)) t d z) :
    (d:ℝ) ≤ loss α / 128 := by
  obtain ⟨hq,hle,_⟩ := mem_fractions.mp hz.1
  have h := (degree_upper w.band_size (large_card hz) (by omega)).trans
    ((log_le_log (by positivity) hle).trans w.log_arc)
  linarith [mul_le_mul_of_nonneg_left w.hb (Nat.cast_nonneg (α:=ℝ) d)]

end Window

theorem first_cost {D B : ℝ} {t : ℕ} (ht : 0 < t) (ht' : (t:ℝ) ≤ D)
    (hB : 0 ≤ B) (hd : log D ≤ B) : log (firstModulus t B) ≤ 5*B := by
  rw [firstModulus,Nat.cast_mul,log_mul (by positivity) (by exact_mod_cast
    (prod_pos (s:=smallPrimes B) (f:=fun p => p^2)
      (fun p hp => pow_pos (mem_smallPrimes.mp hp).1.pos _)).ne'),
    Nat.cast_prod,log_prod (fun p hp => by have := (mem_smallPrimes.mp hp).1.pos; positivity)]
  simp_rw [Nat.cast_pow,log_pow,Nat.cast_ofNat,← mul_sum]
  linarith [(log_le_log (by positivity : 0 < (t:ℝ)) ht').trans hd,log_primes hB]

end GroupIntersective.Sparse
