import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open Filter Finset
open scoped Topology RealInnerProductSpace

/-! A Hilbert-space van der Corput inequality for the polynomial recurrence argument.
The lag average includes zero, so no separate bound on the diagonal is assumed.
All means are taken on the interval from zero to one less than its length. -/
noncomputable section
namespace Progressions.PSZ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : ℝ}

def av (N : ℕ) (u : ℕ → E) : E := (N : ℝ)⁻¹ • ∑ n ∈ range N, u n

lemma av_real (N : ℕ) (u : ℕ → ℝ) : av N u = (∑ n ∈ range N, u n) / N := by
  rw [av, smul_eq_mul, div_eq_inv_mul]

lemma av_comm (N H : ℕ) (u : ℕ → ℕ → E) :
    av N (fun n => av H (u n)) = av H (fun h => av N (fun n => u n h)) := by
  unfold av
  simp only [← smul_sum]
  rw [sum_comm,smul_comm]

lemma av_const {N : ℕ} (hN : 0 < N) (v : E) : av N (fun _ => v) = v := by
  have h : (N:ℝ) ≠ 0 := by positivity
  simp only [av,sum_const,card_range, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ h]

lemma av_add (N : ℕ) (u v : ℕ → E) :
    av N (fun n => u n + v n) = av N u + av N v := by
  simp only [av,sum_add_distrib,smul_add]

lemma av_sub (N : ℕ) (u v : ℕ → E) :
    av N (fun n => u n - v n) = av N u - av N v := by
  simp only [av,sum_sub_distrib,smul_sub]

lemma av_mul (N : ℕ) (r : ℝ) (u : ℕ → ℝ) :
    av N (fun n => r * u n) = r * av N u := by
  rw [av_real,av_real,← mul_sum,mul_div_assoc]

lemma av_mono {N : ℕ} {u v : ℕ → ℝ} (h : ∀ i ∈ range N, u i ≤ v i) :
    av N u ≤ av N v := by
  rw [av_real,av_real]
  exact div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma av_bound {N : ℕ} (hN : 0 < N) {u : ℕ → ℝ} (h : ∀ i ∈ range N, u i ≤ C) :
    av N u ≤ C := (av_mono (v:=fun _ => C) h).trans_eq (av_const hN C)

lemma av_norm_le {N : ℕ} (hN : 0 < N) {u : ℕ → E} (h : ∀ n, ‖u n‖ ≤ C) :
    ‖av N u‖ ≤ C := by
  rw [av,norm_smul, Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (N:ℝ)⁻¹ * ∑ n ∈ range N, ‖u n‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = av N (fun n => ‖u n‖) := by rw [av,smul_eq_mul]
    _ ≤ C := av_bound hN (fun n _ => h n)

lemma av_shift_norm {u : ℕ → E} (h : ∀ n, ‖u n‖ ≤ C) (N k : ℕ) :
    ‖av N (fun n => u (k+n)) - av N u‖ ≤ 2*C*k/N := by
  have e : (∑ n ∈ range N, u (k+n)) - ∑ n ∈ range N, u n =
      (∑ n ∈ range k, u (N+n)) - ∑ n ∈ range k, u n := by
    have e' := sum_range_add u k N
    rw [Nat.add_comm k N,sum_range_add] at e'
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using e'.symm)
  have b (m) : ‖∑ n ∈ range k, u (m+n)‖ ≤ k*C := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (norm_sum_le_of_le (s:=range k) (f:=fun n => u (m+n)) (n:=fun _ => C) (fun n _ => h _))
  have b' : ‖∑ n ∈ range k, u n‖ ≤ k*C := by simpa using b 0
  rw [av,av,← smul_sub,e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [b N,b'])) (by positivity)

section Inner
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma av_inner (N : ℕ) (u : ℕ → F) (x : F) :
    ⟪av N u, x⟫ = av N (fun i => ⟪u i,x⟫) := by
  rw [av,av,real_inner_smul_left,sum_inner,smul_eq_mul]

lemma inner_av (N : ℕ) (u : ℕ → F) (x : F) :
    ⟪x,av N u⟫ = av N (fun i => ⟪x,u i⟫) := by
  rw [av,av,real_inner_smul_right,inner_sum,smul_eq_mul]

def lag (u : ℕ → F) (N h : ℕ) : ℝ := av N (fun n => ⟪u (h+n), u n⟫)


private def lowerTriangle (a : ℕ → ℝ) (k h : ℕ) : ℝ :=
  if k ≤ h then |a (h-k)| else 0

private lemma lowerTriangle_bound (a : ℕ → ℝ) {H k : ℕ} (hk : k ∈ range H) :
    av H (lowerTriangle a k) ≤ av H (fun h => |a h|) := by
  rw [av_real,av_real]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hl := mem_range.mp hk
  calc
    _ = ∑ h ∈ range (k+(H-k)), lowerTriangle a k h := by rw [Nat.add_sub_of_le hl.le]
    _ = ∑ h ∈ range (H-k), |a h| := by
      rw [sum_range_add,sum_eq_zero (fun h hh => ?_),zero_add]
      · simp [lowerTriangle]
      · simp [lowerTriangle,not_le.mpr (mem_range.mp hh)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
      (fun h _ _ => abs_nonneg _)

private lemma lag_shift {u : ℕ → F} (h : ∀ n, ‖u n‖ ≤ C) {N H a b : ℕ}
    (_ha : a ∈ range H) (hb : b ∈ range H) (hle : b ≤ a) :
    av N (fun n => ⟪u (a+n),u (b+n)⟫) ≤ lowerTriangle (lag u N) b a + 2*C^2*H/N := by
  have hc := (norm_nonneg _).trans (h 0)
  have hu (n) : ‖⟪u (a-b+n),u n⟫‖ ≤ C^2 := by
    rw [Real.norm_eq_abs,pow_two]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (h _) (h _) (norm_nonneg _) hc)
  have he := av_shift_norm hu N b
  simp only [← Nat.add_assoc,Nat.sub_add_cancel hle,Real.norm_eq_abs] at he
  have hh : 2*C^2*b/N ≤ 2*C^2*H/N := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hb).le) (by positivity)
  rw [lowerTriangle,if_pos hle,lag]
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans (he.trans hh))).trans
    (add_le_add_left (le_abs_self _) _)

private lemma lag_pair {u : ℕ → F} (h : ∀ n, ‖u n‖ ≤ C) {N H a b : ℕ}
    (ha : a ∈ range H) (hb : b ∈ range H) :
    av N (fun n => ⟪u (a+n),u (b+n)⟫) ≤
      lowerTriangle (lag u N) b a + lowerTriangle (lag u N) a b + 2*C^2*H/N := by
  rcases le_total a b with ab|ab
  · simp_rw [real_inner_comm (u (b+_)) (u (a+_))]
    exact (lag_shift (N:=N) h hb ha ab).trans (by
      have : 0 ≤ lowerTriangle (lag u N) b a := by unfold lowerTriangle; split <;> positivity
      linarith)
  · exact (lag_shift (N:=N) h ha hb ab).trans (by
      have : 0 ≤ lowerTriangle (lag u N) a b := by unfold lowerTriangle; split <;> positivity
      linarith)

private lemma square_av {u : ℕ → F} (h : ∀ n, ‖u n‖ ≤ C) {N H : ℕ} (hH : 0 < H) :
    av N (fun n => ‖av H (fun a => u (a+n))‖^2) ≤
       2*av H (fun k => |lag u N k|) + 2*C^2*H/N := by
  have b : av H (fun a => av H (fun b => lowerTriangle (lag u N) a b)) ≤
      av H (fun k => |lag u N k|) := av_bound hH (fun a ha => lowerTriangle_bound _ ha)
  simp_rw [← real_inner_self_eq_norm_sq,av_inner,inner_av]
  rw [av_comm]
  simp_rw [av_comm N H]
  apply (av_mono (fun a ha => av_mono (fun b hb => lag_pair (N:=N) h ha hb))).trans
  simp_rw [av_add,av_const hH]
  rw [av_comm H H (fun a b => lowerTriangle (lag u N) b a)]
  linarith


private lemma cross_bound {u : ℕ → F} (h : ∀ n, ‖u n‖ ≤ C) {N H : ℕ}
    (hH : 0 < H) (hN : 0 < N) :
    ‖av N u‖ ^ 2 - 2*C^2*H/N ≤
    av N (fun n => ⟪av H (fun a => u (a+n)), av N u⟫) := by
  simp_rw [av_inner H]
  rw [av_comm]
  have hc := (norm_nonneg _).trans (h 0)
  conv_lhs => rw [← av_const hH (‖av N u‖ ^ 2 - 2*C^2*H/N)]
  apply av_mono
  intro a ha
  rw [← av_inner]
  have hd : ‖av N (fun n => u (a+n)) - av N u‖ ≤ 2*C*H/N := by
    apply (av_shift_norm h N a).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp ha).le) (by positivity)
  have he := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hd (av_norm_le hN h) (norm_nonneg _) (by positivity))
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at he
  rw [show 2*C*H/N*C=2*C^2*H/N by ring] at he
  linarith [(abs_le.mp he).1]

/-- A finite inequality with the endpoints of the shifted interval retained. -/
theorem van_der_corput_bound {u : ℕ → F} (h : ∀ n, ‖u n‖ ≤ C) {N H : ℕ}
    (hN : 0 < N) (hH : 0 < H) :
    ‖av N u‖^2 ≤ 2*av H (fun k => |lag u N k|) + 6*C^2*H/N := by
  have h0 : 0 ≤ av N (fun n => ‖av H (fun a => u (a+n)) - av N u‖^2) := by
    rw [av_real]
    exact div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  simp_rw [norm_sub_sq_real] at h0
  rw [av_add,av_sub,av_mul,av_const hN] at h0
  rw [show 6*C^2*H/N=3*(2*C^2*H/N) by ring]
  linarith [square_av (N:=N) h hH, cross_bound h hH hN]

/-- Hilbert-space van der Corput. It suffices to make the average absolute lag
correlation arbitrarily small by choosing the lag bound before the cutoff. -/
theorem van_der_corput {u : ℕ → F} (h : ∀ n, ‖u n‖ ≤ C)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧
      ∀ᶠ N in atTop, av H (fun k => |lag u N k|) < ε) :
    Tendsto (fun N => av N u) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨H,hH,hb⟩ := hl (ε^2/4) (by positivity)
  have hd := (tendsto_const_div_atTop_nhds_zero_nat (6*C^2*H)).eventually_lt_const
    (show 0 < ε^2/2 by positivity)
  filter_upwards [hb,hd,eventually_gt_atTop 0] with N hn he hN
  rw [dist_zero_right]
  nlinarith [van_der_corput_bound h hN hH]

/-- The common situation in weak-mixing arguments where every fixed lag has
a limiting correlation whose absolute value vanishes in Cesàro mean. -/
theorem van_der_corput_of_limits {u : ℕ → F} {a : ℕ → ℝ} (h : ∀ n, ‖u n‖ ≤ C)
    (hlim : ∀ k, Tendsto (fun N => lag u N k) atTop (𝓝 (a k)))
    (ha : Tendsto (fun H => av H (fun k => |a k|)) atTop (𝓝 0)) :
    Tendsto (fun N => av N u) atTop (𝓝 0) := by
  apply van_der_corput h
  intro ε hε
  obtain ⟨H,hH,hv⟩ := ((eventually_gt_atTop 0).and (ha.eventually_lt_const hε)).exists
  have hfin : Tendsto (fun N => av H (fun k => |lag u N k|)) atTop
      (𝓝 (av H (fun k => |a k|))) := by
    simp only [av_real]
    exact (tendsto_finsetSum _ (fun j _ => (hlim j).abs)).div_const _
  exact ⟨H,hH,hfin.eventually_lt_const hv⟩


/-- Discard any fixed finite number of exceptional lags. In the polynomial
application these are the lags for which shifted polynomials collide. -/
theorem van_der_corput_eventual {u : ℕ → F} {a : ℕ → ℝ} (h : ∀ n, ‖u n‖ ≤ C)
    (hlim : ∀ᶠ k in atTop, Tendsto (fun N => lag u N k) atTop (𝓝 (a k)))
    (ha : Tendsto (fun H => av H (fun k => |a k|)) atTop (𝓝 0)) :
    Tendsto (fun N => av N u) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp hlim
  apply van_der_corput h
  intro ε hε
  have hc := (norm_nonneg _).trans (h 0)
  have he : 0 < ε/3 := by positivity
  obtain ⟨H,⟨⟨hH,hH'⟩,hv⟩,hd⟩ :=
    ((((eventually_gt_atTop 0).and (eventually_ge_atTop K)).and
      (ha.eventually_lt_const he)).and
      ((tendsto_const_div_atTop_nhds_zero_nat (K*C^2)).eventually_lt_const he)).exists
  let b := fun k : ℕ => if k < K then C^2 else (0:ℝ)
  have hb : av H b = K*C^2/H := by
    rw [av_real]
    have eq : (∑ i ∈ range H, b i) = K*C^2 := by
      conv_lhs => rw [← Nat.add_sub_of_le hH',sum_range_add]
      rw [show (∑ i ∈ range K, b i) = ∑ _i ∈ range K, C^2 from
        sum_congr rfl (fun i hi => if_pos (mem_range.mp hi))]
      simp [b,nsmul_eq_mul]
    rw [eq]
  have hu : ∀ᶠ N in atTop, ∀ k ∈ range H, |lag u N k| ≤ |a k| + b k + ε/3 := by
    rw [eventually_all_finset]
    intro k _
    by_cases hk : k < K
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hlag : |lag u N k| ≤ C^2 := by
        rw [lag,← Real.norm_eq_abs]
        apply av_norm_le hN
        intro n
        rw [Real.norm_eq_abs,pow_two]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (h _) (h _) (norm_nonneg _) hc)
      simp only [b,if_pos hk]
      linarith [abs_nonneg (a k)]
    · have hn := hK k (not_lt.mp hk)
      exact (hn.abs.eventually_lt_const (show |a k| < |a k| + b k + ε/3 by
        simp [b,hk,he])).mono (fun _ hl => hl.le)
  refine ⟨H,hH,?_⟩
  filter_upwards [hu] with N hN
  refine (av_mono hN).trans_lt ?_
  rw [av_add,av_add,av_const hH,hb]
  linarith

end Inner
end Progressions.PSZ

