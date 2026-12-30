import Progressions.PSZMixSystem

open Filter Finset Polynomial MeasureTheory
open scoped Topology RealInnerProductSpace Classical
noncomputable section
namespace Progressions.PSZ.Mix
variable {R : Type} [CommRing R] {D : ℕ}

/-! Correlations in the polynomial weak-mixing PET step. A linear shift
combines with the matching unshifted factor. A nonlinear shift has its
own index, except at the finitely many exceptional lags. -/

variable (s : Finset R[X]) (f : R[X] → Obs R) (h : ℕ)
def lagged (p : R[X]) := act (p.eval (h:R)) (f p)

def folded (p : R[X]) :=
  if 1 < p.natDegree then f p else f p * lagged f h p

def both (p : R[X]) :=
  if p ∈ s then folded f h p else lagged f h (shift (-(h:R)) p)

theorem fold_pair (hs : proper s D) (n : ℕ) :
    family s f n * family s f (h+n) =
      family s (folded f h) n *
      ∏ p ∈ nonlinear s, act ((shift (h:R) p).eval (n:R)) (lagged f h p) := by
  let v (p : R[X]) := act ((shift (h:R) p).eval (n:R)) (lagged f h p)
  have ev (p : R[X]) : v p = act (p.eval ((h+n:ℕ):R)) (f p) := by
    unfold v lagged
    rw [act_act,shift_eval,sub_add_cancel,Nat.cast_add,add_comm (n:R)]
  have he : (∏ p ∈ nonlinear s, v p) =
      ∏ p ∈ s, if 1 < p.natDegree then v p else 1 := by
    rw [prod_ite,prod_const_one,mul_one]; rfl
  change family s f n * family s f (h+n) =
    family s (folded f h) n * ∏ p ∈ nonlinear s, v p
  rw [he]
  unfold family
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  rw [← ev p]
  unfold folded
  split
  · rfl
  · rename_i he'
    obtain ⟨hz,hd,_⟩ := hs p hp
    unfold v
    rw [mul_one,map_mul,shift_linear _ (by omega) hz]

theorem paired_family (hs : proper s D) (hd : Disjoint s (extra s h)) (n : ℕ) :
    family s f n * family s f (h+n) = family (paired s h) (both s f h) n := by
  rw [fold_pair s f h hs n,family,family,paired,prod_union hd]
  congr 1
  · exact prod_congr rfl (fun p hp => by simp only [both,if_pos hp])
  · have hi : Set.InjOn (shift (h:R)) (nonlinear s : Set R[X]) := by
      intro p hp q hq e
      have he := congrArg (shift (-(h:R))) e
      rwa [shift_inv _ (hs p (mem_filter.mp hp).1).1,shift_inv _ (hs q (mem_filter.mp hq).1).1] at he
    rw [extra,prod_image hi]
    apply prod_congr rfl
    intro p hp
    have hx : shift (h:R) p ∉ s := fun he => disjoint_left.mp hd he (mem_image_of_mem _ hp)
    rw [both,if_neg hx,shift_inv _ (hs p (mem_filter.mp hp).1).1]

theorem reduced_family (b : R[X]) (hb : b ∈ s) (n : ℕ) :
    act (-b.eval (n:R)) (family s f n) = f b *
      family ((s.erase b).image (fun p => p-b)) (fun q => f (q+b)) n := by
  have hi : Set.InjOn (fun p => p-b) (s.erase b : Set R[X]) :=
    fun _ _ _ _ he => sub_left_injective he
  unfold family
  rw [map_prod,prod_image hi,← mul_prod_erase _ _ hb]
  simp only [act_act,neg_add_cancel,act_zero,sub_add_cancel,eval_sub]
  simp only [sub_eq_neg_add]

variable [Countable R] (μ : State R)

theorem lag_limit (hμ : Invariant μ) (hs : proper s D) (hd : Disjoint s (extra s h))
    (b : R[X]) (hb : b ∈ s) (ih : Averages μ (reduced s b h)) :
    Tendsto (fun N => lag (fun n => hilb μ (family s f n)) N h) atTop
      (𝓝 (∏ p ∈ paired s h, mean μ (both s f h p))) := by
  have hm : b ∈ paired s h := mem_union_left _ hb
  have hi : Set.InjOn (fun p => p-b) ((paired s h).erase b : Set R[X]) :=
    fun _ _ _ _ he => sub_left_injective he
  have ht := ih (fun q => both s f h (q+b)) (both s f h b)
  unfold reduced at ht
  rw [prod_image hi] at ht
  simp only [sub_add_cancel] at ht
  rw [← mul_prod_erase _ _ hm]
  apply ht.congr
  intro N
  unfold lag
  congr 1
  ext n
  rw [hilb_pair,paired_family s f h hs hd n,
    ← mean_act hμ (-b.eval (n:R)) (family _ _ _),reduced_family _ _ b hm]


omit [Countable R] in
def lagMean : ℝ :=
  (∏ p ∈ s, mean μ (folded f h p)) * ∏ p ∈ nonlinear s, mean μ (f p)

theorem lagMean_eq (hμ : Invariant μ) (hs : proper s D) (hd : Disjoint s (extra s h)) :
    lagMean s f h μ = ∏ p ∈ paired s h, mean μ (both s f h p) := by
  unfold lagMean
  rw [paired,prod_union hd]
  congr 1
  · exact prod_congr rfl (fun p hp => by simp only [both,if_pos hp])
  · have hi : Set.InjOn (shift (h:R)) (nonlinear s : Set R[X]) := by
      intro p hp q hq e
      have he := congrArg (shift (-(h:R))) e
      rwa [shift_inv _ (hs p (mem_filter.mp hp).1).1,shift_inv _ (hs q (mem_filter.mp hq).1).1] at he
    rw [extra,prod_image hi]
    apply prod_congr rfl
    intro p hp
    have hx : shift (h:R) p ∉ s := fun he => disjoint_left.mp hd he (mem_image_of_mem _ hp)
    rw [both,if_neg hx,shift_inv _ (hs p (mem_filter.mp hp).1).1,lagged,mean_act hμ]

omit [Countable R] in
private theorem folded_bound (p : R[X]) :
    |mean μ (folded f h p)| ≤ ‖f p‖ + ‖f p‖ ^ 2 := by
  apply (mean_bound _ _).trans
  unfold folded
  split
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · apply (norm_mul_le _ _).trans
    refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (act_norm _ _) (norm_nonneg _)

omit [Countable R] in
private theorem lagMean_bound {p : R[X]} (hp : p ∈ s) :
    |lagMean s f h μ| ≤
      |mean μ (folded f h p)| *
       ((∏ q ∈ s.erase p, (‖f q‖ + ‖f q‖^2)) * ∏ q ∈ nonlinear s, ‖f q‖) := by
  rw [lagMean,←mul_prod_erase _ _ hp,mul_assoc,abs_mul,abs_mul,abs_prod,abs_prod]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (prod_le_prod (fun _ _ => abs_nonneg _) (fun q _ => folded_bound f h μ q))
      (prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => mean_bound _ _))
      (prod_nonneg fun _ _ => abs_nonneg _) (prod_nonneg fun _ _ => by positivity))
    (abs_nonneg _)

omit [Countable R] in
theorem folded_tendsto (hs : proper s D) (hw : WeakMix μ) {p : R[X]} (hp : p ∈ s)
    (hz : mean μ (f p) = 0) :
    Tendsto (fun H => av H (fun k => |mean μ (folded f k p)|)) atTop (𝓝 0) := by
  obtain ⟨h0,hpos,_⟩ := hs p hp
  by_cases hd : 1 < p.natDegree
  · simp [folded,hd,hz,av]
  · have hd' : p.natDegree = 1 := by omega
    have hne : p.coeff 1 ≠ 0 := by
      rw [←hd',coeff_natDegree,leadingCoeff_ne_zero]
      rintro rfl
      simp at hpos
    simp only [folded,if_neg hd,lagged,eval_linear hd' h0]
    exact hw _ hne _ hz

omit [Countable R] in
theorem lagMean_tendsto (hs : proper s D) (hw : WeakMix μ) {p : R[X]} (hp : p ∈ s)
    (hz : mean μ (f p) = 0) :
    Tendsto (fun H => av H (fun k => |lagMean s f k μ|)) atTop (𝓝 0) := by
  let B := (∏ q ∈ s.erase p, (‖f q‖ + ‖f q‖^2)) * ∏ q ∈ nonlinear s, ‖f q‖
  have hl := (folded_tendsto s f μ hs hw hp hz).const_mul B
  rw [mul_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
  · intro H
    change 0 ≤ av H _
    rw [av_real]
    exact div_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
  · intro H
    change av H _ ≤ B * av H _
    rw [← av_mul]
    apply av_mono
    intro k _
    rw [mul_comm]
    exact lagMean_bound s f k μ hp


variable [IsAddTorsionFree R]

/-- The weakly mixing PET step. Centering can occur at any index; the
pivot is chosen using only the degrees. -/
theorem centered_step (hμ : Invariant μ) (hw : WeakMix μ) (hs : proper s D)
    (ih : ∀ t : Finset R[X], proper t D →
      PET.WeightLT D (rank t D) (rank s D) → Averages μ t) : Centered μ s := by
  intro u p hp hz
  obtain ⟨b,hb,hm⟩ := exists_min_image s natDegree ⟨p,hp⟩
  refine van_der_corput_eventual (fun n => (hilb_bound _ _).trans (family_bound s u n)) ?_
    (lagMean_tendsto s u μ hs hw hp hz)
  filter_upwards [disjoint_eventually s] with k hk
  rw [lagMean_eq s u k μ hμ hs hk]
  exact lag_limit s u k μ hμ hs hk b hb
    (ih _ (reduced_proper s hs hb k) (descend s hs k hb hm))

/-- Weakly mixing PET, with values in an integer lattice (or more generally
a countable commutative ring whose additive group has no torsion). The
polynomials are distinct, nonconstant and vanish at zero. -/
theorem weak_mixing_pet (hμ : Invariant μ) (hw : WeakMix μ) (hs : proper s D) :
    Averages μ s := by
  generalize e : rank s D = w
  revert s
  apply (PET.weightLT_wellFounded D).induction w
  intro v ih t ht he
  apply averages_of_centered
  apply centered_step t μ hμ hw ht
  intro y hy hr
  rw [he] at hr
  exact ih _ hr y hy rfl

end Progressions.PSZ.Mix

