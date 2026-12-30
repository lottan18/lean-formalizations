import OddPowers.Difference
import OddPowers.Abel
/-! Control of the derivative of the smoothed sum on a residue class. -/

noncomputable section
open Complex Finset
namespace OddPowers

variable {z : ℂ} {t q : ℝ} {k L : ℕ}

def step (k : ℕ) (q t : ℝ) : ℝ := k * t^(k-1) * q
def speed (k : ℕ) (z : ℂ) (t : ℝ) := kernel k z t * (-z * (↑((k:ℝ)*t^(k-1)):ℂ))
def track (k : ℕ) (z : ℂ) (q : ℝ) (L : ℕ) (t : ℝ) :=
  ∑ j ∈ range L, kernel k z (q*j+t)

lemma step_mono (hq : 0 ≤ q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    step k q a ≤ step k q b := by unfold step; gcongr

lemma step_compare (hq : 0 < q) (ht : 0 ≤ t) (k : ℕ) :
    step k q t ≤ (t+q)^k - t^k ∧ (t+q)^k - t^k ≤ step k q (t+q) := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x^k)
    (fun x => (k:ℝ)*x^(k-1)) (show t < t+q by linarith)
    (by fun_prop) (fun x _ => hasDerivAt_pow k x)
  rw [add_sub_cancel_left,eq_div_iff hq.ne'] at he
  rw [← he]
  exact ⟨step_mono hq.le ht hx.1.le,step_mono hq.le (ht.trans hx.1.le) hx.2.le⟩

lemma kernel_deriv (k : ℕ) (z : ℂ) (t : ℝ) :
    HasDerivAt (kernel k z) (speed k z t) t := by
  simpa only [kernel,speed,ofReal_pow] using!
    (((hasDerivAt_pow k t).ofReal_comp.const_mul (-z)).cexp)

lemma kernel_le (k : ℕ) (hz : 0 < z.re) (ht : 0 ≤ t) :
    ‖kernel k z t‖ ≤ 1 := by
  rw [kernel_norm]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

lemma step_approx (hz : 0 < z.re) (hq : 0 < q) (ht : 0 ≤ t)
    (h : ‖z‖ * step k q t ≤ 1/8) :
    ‖(q:ℂ) * speed k z t -
      (kernel k z (t+q) - kernel k z t) * (average z (step k q t))⁻¹‖ ≤
      2 * (‖z‖ * step k q (t+q) - ‖z‖ * step k q t) := by
  let d := step k q t
  let D := (t+q)^k-t^k
  have hd : 0 ≤ d := by unfold d step; positivity
  obtain ⟨hdD,hD⟩ := step_compare hq ht k
  have ha : average z d ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num) (average_lower hz hd h))
  have he : kernel k z (t+q) = kernel k z t * pulse z D := by
    simp only [kernel,pulse,D,← exp_add]
    push_cast
    congr 1
    ring
  have hs : (q:ℂ) * speed k z t = kernel k z t * (-z*d) := by
    unfold d step speed
    push_cast
    ring
  have hp : (q:ℂ)*speed k z t - (kernel k z (t+q)-kernel k z t) * (average z d)⁻¹ =
      kernel k z t * (pulse z d - pulse z D) * (average z d)⁻¹ := by
    rw [hs,he,(sub_eq_iff_eq_add.mp (average_eq z d).symm)]
    field_simp
    ring
  rw [hp,norm_mul,norm_mul,norm_sub_rev (pulse z d),← mul_sub,mul_comm 2]
  refine mul_le_mul ?_ (average_inv hz hd h) (norm_nonneg _) ?_
  · apply (mul_le_of_le_one_left (norm_nonneg _) (kernel_le k hz ht)).trans
    exact (pulse_diff hz hd hdD).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub hD le_rfl) (norm_nonneg _))
  exact mul_nonneg (norm_nonneg _) (sub_nonneg.mpr (hdD.trans hD))

lemma track_deriv (k : ℕ) (z : ℂ) (q t : ℝ) (L : ℕ) :
    HasDerivAt (track k z q L) (∑ j ∈ range L, speed k z (q*j+t)) t := by
  unfold track
  refine HasDerivAt.fun_sum (A:=fun (j : ℕ) t => kernel k z (q*j+t)) ?_
  intro j _
  simpa only [one_smul,Function.comp_def] using
    (kernel_deriv k z (q*j+t)).scomp t ((hasDerivAt_id' t).const_add (q*j))


private lemma variation_sum {u v : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i < L, v i ≤ C * (u (i+1) - u i)) (h0 : 0 ≤ u 0) (h1 : u L ≤ 1/8) :
    ∑ i ∈ range L, v i ≤ C * (1/8) := by
  apply (sum_le_sum (fun i hi => h i (mem_range.mp hi))).trans
  rw [← mul_sum,sum_range_sub]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ h0).trans h1) hC

lemma speed_sum (hz : 0 < z.re) (hq : 0 < q) (ht : 0 ≤ t)
    (h : ‖z‖ * step k q (q*L+t) ≤ 1/8) :
    ‖∑ j ∈ range L, speed k z (q*j+t)‖ ≤ 10/q := by
  let x (j : ℕ) := q*j+t
  let u (j : ℕ) := ‖z‖ * step k q (x j)
  let f (j : ℕ) := kernel k z (x j)
  let g (j : ℕ) := (average z (step k q (x j)))⁻¹
  let r (j : ℕ) := f (j+1) - f j
  have hx (j : ℕ) : 0 ≤ x j := by unfold x; positivity
  have he (j : ℕ) : x (j+1) = x j + q := by unfold x; push_cast; ring
  have hd (j : ℕ) : 0 ≤ step k q (x j) := by have := hx j; unfold step; positivity
  have hu0 : 0 ≤ u 0 := mul_nonneg (norm_nonneg _) (hd 0)
  have hu (j : ℕ) (hj : j ≤ L) : u j ≤ 1/8 := by
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact step_mono hq.le (hx j) (by unfold x; gcongr)
  have hf (j : ℕ) (_ : j ≤ L) : ‖partialSum r j‖ ≤ 2 := by
    rw [partialSum,sum_range_sub]
    exact (norm_sub_le _ _).trans ((add_le_add (kernel_le k hz (hx j))
      (kernel_le k hz (hx 0))).trans (by norm_num))
  have hg : ∑ j ∈ range L, ‖g j - g (j+1)‖ ≤ 4 * (1/8) := by
    refine variation_sum (u:=u) (by norm_num) ?_ hu0 h
    intro j hj
    exact average_inv_diff hz (hd j)
      (step_mono hq.le (hx j) (by rw [he]; linarith)) (hu _ hj)
  have hr : ‖∑ j ∈ range L, r j*g j‖ ≤ 5 := by
    apply (abel_bound g hf).trans
    have hl : ‖g L‖ ≤ 2 := average_inv hz (hd L) h
    linarith
  have herr : ‖∑ j ∈ range L, ((q:ℂ)*speed k z (x j) - r j*g j)‖ ≤ 2*(1/8) := by
    apply (norm_sum_le _ _).trans
    refine variation_sum (u:=u) (by norm_num) ?_ hu0 h
    intro j hj
    unfold r f g u
    rw [he]
    exact step_approx hz hq (hx j) (hu _ hj.le)
  rw [sum_sub_distrib,← mul_sum] at herr
  have hh : ‖(q:ℂ) * ∑ i ∈ range L, speed k z (x i)‖ ≤ 10 :=
    (norm_le_norm_sub_add _ _).trans ((add_le_add herr hr).trans (by norm_num))
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hq,mul_comm] at hh
  exact (le_div_iff₀ hq).mpr hh

lemma track_diff (hz : 0 < z.re) (hq : 0 < q)
    (h : ‖z‖ * step k q (q*L+q) ≤ 1/8)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 q) (hb : b ∈ Set.Icc 0 q) :
    ‖track k z q L b - track k z q L a‖ ≤ 10/q * |b-a| := by
  rw [← Real.norm_eq_abs]
  refine (convex_Icc (0:ℝ) q).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (track_deriv k z q x L).hasDerivWithinAt) ?_ ha hb
  intro x hx
  apply speed_sum hz hq hx.1
  exact le_trans (mul_le_mul_of_nonneg_left (step_mono hq.le (add_nonneg
    (by positivity) hx.1) (by gcongr; exact hx.2)) (norm_nonneg _)) h

end OddPowers
