import GroupIntersective.Terminal

/-! Uniform subpolynomial factors in the proof of Lemma 8.3. -/
noncomputable section
open Real Filter Polynomial Finset GroupIntersective.Sieve
namespace GroupIntersective

def Subpower (f : ℝ → ℝ) := ∀ η : ℝ, 0 < η →
  ∀ᶠ X : ℝ in atTop, 0 ≤ f X ∧ f X ≤ X^η

namespace Subpower
variable {f g : ℝ → ℝ}

theorem const {a : ℝ} (ha : 0 ≤ a) : Subpower (fun _ => a) := by
  intro η hη
  exact ((tendsto_rpow_atTop hη).eventually_ge_atTop a).mono fun _ h => ⟨ha,h⟩

theorem mul (hf : Subpower f) (hg : Subpower g) : Subpower (fun X => f X * g X) := by
  intro η hη
  filter_upwards [eventually_gt_atTop 0,hf (η/2) (by positivity),
    hg (η/2) (by positivity)] with X hX hu hv
  refine ⟨mul_nonneg hu.1 hv.1,(mul_le_mul hu.2 hv.2 hv.1 (hu.1.trans hu.2)).trans_eq ?_⟩
  rw [← Real.rpow_add hX,add_halves]

theorem pow (hf : Subpower f) (n : ℕ) : Subpower (fun X => f X ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const zero_le_one
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem logPower (a : ℝ) : Subpower (fun X => (log X)^a) := by
  intro η hη
  filter_upwards [eventually_gt_atTop 1,(isLittleO_log_rpow_rpow_atTop a hη).bound one_pos]
    with X hX h
  have hl := log_pos hX
  have hx : 0 < X := by linarith
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),
    abs_of_pos (by positivity)] at h
  exact ⟨by positivity,h⟩

theorem log : Subpower Real.log := by simpa using logPower 1

theorem weyl {ε : ℝ} (he : 0 < ε) : Subpower (weylCutoff ε) := by
  intro η hη
  filter_upwards [weylCutoff_small he hη one_pos 1] with X h
  exact ⟨(exp_pos _).le,by simpa using h⟩

end Subpower

theorem J_le {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ : ℕ, 0 < ℓ → ∀ X : ℝ, 1 ≤ log X →
      J (auxiliary hi ℓ) (sieveCutoff X) ≤ C * (log X)^(h.natDegree-1) := by
  obtain ⟨R,hR,hp⟩ := lemma_6_4 hi hk
  let k := h.natDegree-1
  let A := weightConstant k / (log 2)^k
  have hA : 0 < A := div_pos (weightConstant_pos k) (pow_pos (log_pos (by norm_num)) k)
  refine ⟨A*R,by positivity,?_⟩
  intro ℓ hℓ X hX
  let U := sieveCutoff X
  let f := auxiliary hi ℓ
  have hu : 2 ≤ U := (cutoff_bounds hX k).1
  have hlog : 0 < log U := log_pos (by linarith)
  have hlu : log U ≤ log X := by
    rw [show U = exp _ by rfl,log_exp]
    exact rpow_le_self_of_one_le hX (by norm_num)
  have hs : 0 < ∏ p ∈ smallPrimes U, localFactor f p := prod_pos fun _ hp =>
    localFactor_pos (show 2 ≤ f.natDegree by unfold f; rwa [auxiliary_degree hi hℓ])
      (mem_smallPrimes.mp hp).1
  obtain ⟨h₁,h₂⟩ := hp ℓ hℓ U hu
  have hh : ((log U)^k)⁻¹ ≤ A * (R * ∏ p ∈ smallPrimes U, localFactor f p) :=
    h₂.trans (mul_le_mul_of_nonneg_left h₁ hA.le)
  rw [J,prod_inv_distrib,inv_le_iff_one_le_mul₀ hs]
  have hb := (inv_le_iff_one_le_mul₀ (by positivity : 0 < (log U)^k)).mp hh
  apply le_trans hb
  calc
    _ = (∏ p ∈ smallPrimes U, localFactor f p) * (A*R*(log U)^k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlog.le hlu _) (by positivity)) hs.le
    _ = _ := mul_comm _ _

def bMax (h : ℤ[X]) (ε X : ℝ) :=
  ((coefficientConstant h : ℝ)+1) * (weylCutoff ε X)^(h.natDegree-1)

theorem bMax_slow (h : ℤ[X]) {ε : ℝ} (he : 0 < ε) : Subpower (bMax h ε) := by
  have hc : 0 ≤ (coefficientConstant h:ℝ) := by exact_mod_cast coefficientConstant_nonneg h
  exact (Subpower.const (show 0 ≤ (coefficientConstant h:ℝ)+1 by positivity)).mul
    ((Subpower.weyl he).pow _)

theorem b_le {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree) {ℓ : ℕ}
    (hℓ : 0 < ℓ) {ε X : ℝ} (hle : (ℓ:ℝ) ≤ weylCutoff ε X) :
    ((auxiliary hi ℓ).leadingCoeff:ℝ) ≤ bMax h ε X := by
  have hc : 0 ≤ (coefficientConstant h:ℝ) := by exact_mod_cast coefficientConstant_nonneg h
  have hb : ((auxiliary hi ℓ).leadingCoeff:ℝ) ≤
      (coefficientConstant h:ℝ)*(ℓ:ℝ)^(h.natDegree-1) := by
    unfold leadingCoeff
    exact_mod_cast (le_abs_self _).trans (remark_4_2 hi (by omega) hℓ _)
  exact hb.trans (mul_le_mul (by linarith : (coefficientConstant h:ℝ) ≤ _+1)
    (pow_le_pow_left₀ (by positivity) hle _) (by positivity) (by positivity))

def TMax (h : ℤ[X]) (ε X : ℝ) :=
  logWeight h.natDegree X *
    (bMax h ε X * (((h.natDegree:ℝ)+2) * log X)^(h.natDegree^2))

theorem TMax_slow (h : ℤ[X]) {ε : ℝ} (he : 0 < ε) : Subpower (TMax h ε) :=
  (Subpower.logPower _).mul ((bMax_slow h he).mul (((Subpower.const
    (show 0 ≤ (h.natDegree:ℝ)+2 by positivity)).mul Subpower.log).pow _))

theorem T_le {h : ℤ[X]} {ε b X N : ℝ} (hx : 1 < X) (hb : 1 ≤ b) (hb' : b ≤ bMax h ε X)
    (hbX : b ≤ X) (hn : 1 ≤ N) (hnX : N ≤ X) (hlog : 1 ≤ log X) :
    weylT h.natDegree X b N ≤ TMax h ε X := by
  let k := h.natDegree
  have hX : 0 < X := by linarith
  have hl : 0 < log X := by linarith
  have hb0 : 0 < b := by linarith
  have hn0 : 0 < N := by linarith
  have hx' : 1 ≤ b*N^(k+1) := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hn)
  have ht : log (b*N^(k+1)) ≤ ((k:ℝ)+2) * log X := by
    refine (log_le_log (show 0 < b*N^(k+1) by positivity)
      (mul_le_mul hbX (pow_le_pow_left₀ hn0.le hnX _) (by positivity) hX.le)).trans_eq ?_
    rw [log_mul hX.ne' (by positivity),log_pow,Nat.cast_add,Nat.cast_one]
    ring
  have hp := pow_le_pow_left₀ (log_nonneg hx') ht (k^2)
  have hm := mul_le_mul hb' hp (pow_nonneg (log_nonneg hx') _) (hb0.le.trans hb')
  have hh : 1 ≤ bMax h ε X * (((k:ℝ)+2)*log X)^(k^2) :=
    one_le_mul_of_one_le_of_one_le (hb.trans hb') (one_le_pow₀
      (one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg (α:=ℝ) k)]) hlog))
  apply mul_le_mul_of_nonneg_left _ (by unfold logWeight; positivity)
  exact (Real.rpow_le_rpow (mul_nonneg hb0.le (pow_nonneg (log_nonneg hx') _)) hm
    (by positivity)).trans (rpow_le_self_of_one_le hh
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))

end GroupIntersective
