import Progressions.PSZMixRelPairs

open Filter Finset Polynomial MeasureTheory
open scoped Topology RealInnerProductSpace Classical
noncomputable section
namespace Progressions.PSZ.Mix.Rel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {R : Type} [CommRing R] (T : System R μ) {D : ℕ}


variable [IsProbabilityMeasure μ]

lemma mean_mul_l1 {u v : Ω → ℝ} {B : ℝ} (hu : Good μ u) (hv : Good μ v)
    (h : Bdd μ u B) : |mean μ (u*v)| ≤ B*l1 μ v := by
  unfold mean l1
  rw [← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (hu.mul hv).int.abs (hv.int.abs.const_mul _)
  unfold Bdd at h
  filter_upwards [h] with x hx
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

variable (s : Finset R[X]) (f : R[X] → Ω → ℝ) {B : ℝ}

lemma family_l1_bound (hf : ∀ p, Good μ (f p)) (hB : ∀ p ∈ s, Bdd μ (f p) B)
    {p : R[X]} (hp : p ∈ s) {u : Ω → ℝ} (hu : Weight T u) (n : ℕ) :
    |mean μ (u * family T s f n)| ≤ B ^ (s.erase p).card * l1 μ (f p) := by
  have he : family T s f n =
      family T (s.erase p) f n * T.act (p.eval (n:R)) (f p) := by
    unfold family
    rw [← mul_prod_erase _ _ hp, mul_comm]
  rw [he,← mul_assoc,← l1_act T (p.eval (n:R)) (hf p)]
  refine mean_mul_l1 (hu.good.mul (family_good T hf _ _)) ((hf p).act T _) ?_
  simpa only [one_mul] using hu.2.mul
    (family_bdd T (s:=s.erase p) (f:=f) (fun q hq => hB q (mem_erase.mp hq).2) n)

theorem model_bound (h : ℕ) (hs : proper s D) (hf : ∀ p, Good μ (f p))
    {w : ℕ → Ω → ℝ} (hw : ∀ n, Weight T (w n)) {p : R[X]} (hp : p ∈ s)
    (hB : 1 ≤ B) (hb : ∀ p ∈ s, Bdd μ (f p) B) {N : ℕ} (hN : 0 < N) :
    |model T s f h w N| ≤ (B^2)^(s.card + s.card) * l1 μ (T.proj (folded T f h p)) := by
  let F := T.proj ∘ both T s f h
  have hf' := both_good T s f h hf
  have hF (q) : Good μ (F q) := (hf' q).proj T
  have hb' : ∀ q ∈ paired s h, Bdd μ (F q) (B^2) :=
    fun q hq => (both_bdd T s f h hs hB hb q hq).proj T (hf' q)
  have hc : ((paired s h).erase p).card ≤ s.card + s.card := by
    apply (card_le_card (erase_subset _ _)).trans
    apply (card_union_le _ _).trans
    exact Nat.add_le_add_left (card_image_le.trans (card_filter_le _ _)) _
  rw [← Real.norm_eq_abs, model]
  apply av_norm_le hN
  intro n
  rw [Real.norm_eq_abs]
  apply (family_l1_bound T (paired s h) F hF hb' (mem_union_left _ hp)
    ((hw n).mul (hw (h+n))) n).trans
  have he : F p = T.proj (folded T f h p) := by simp only [F,Function.comp_apply,both,if_pos hp]
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_pow₀ hB) hc) l1_nonneg

omit [IsProbabilityMeasure μ] in
lemma folded_tendsto (hf : ∀ p, Good μ (f p)) (hs : proper s D) (hw : WeakMix T)
    {p : R[X]} (hp : p ∈ s) (hz : T.proj (f p) =ᵐ[μ] 0) :
    Tendsto (fun H => av H (fun k => l1 μ (T.proj (folded T f k p)))) atTop (𝓝 0) := by
  obtain ⟨h0,hpos,_⟩ := hs p hp
  by_cases hd : 1 < p.natDegree
  · have he : l1 μ (T.proj (f p)) = 0 := by
      unfold l1
      rw [integral_congr_ae (g:=fun _ => (0:ℝ)) ?_,integral_zero]
      filter_upwards [hz] with x hx
      simp [hx]
    simp [folded,hd,he,av]
  · have hd' : p.natDegree = 1 := by omega
    have hne : p.coeff 1 ≠ 0 := by
      rw [←hd',coeff_natDegree,leadingCoeff_ne_zero]
      rintro rfl
      simp at hpos
    simp only [folded,if_neg hd,lagged,eval_linear hd' h0]
    exact hw _ hne _ (hf p) hz

variable [IsAddTorsionFree R]

/-- PET step for relative weak mixing. The error is small after averaging
over the lag, with no convergence assumption for the base averages. -/
theorem centered_step (hw : WeakMix T) (hs : proper s D)
    (ih : ∀ t : Finset R[X], proper t D →
      PET.WeightLT D (rank t D) (rank s D) → Averages T t) : Centered T s := by
  intro u hu p hp hz w hwt
  obtain ⟨b,hb,hm⟩ := exists_min_image s natDegree ⟨p,hp⟩
  obtain ⟨M,hM,hμ⟩ := Good.uniform s hu
  let L := (M^2)^(s.card + s.card)
  let a (k : ℕ) := L * l1 μ (T.proj (folded T u k p))
  have ha : Tendsto (fun H => av H (fun k => |a k|)) atTop (𝓝 0) := by
    have hp' (k) : 0 ≤ a k := mul_nonneg (by unfold L; positivity) l1_nonneg
    have hl := (folded_tendsto T s u hu hs hw hp hz).const_mul L
    rw [mul_zero] at hl
    simp_rw [fun k => abs_of_nonneg (hp' k),a,av_mul]
    exact hl
  have huni (n : ℕ) : ‖hilb μ (w n * family T s u n)‖ ≤ 1 * M^s.card := by
    have hM' : 0 ≤ M := zero_le_one.trans hM
    exact hilb_bound ((hwt n).good.mul (family_good T hu s n)) (by positivity)
      ((hwt n).2.mul (family_bdd T hμ n))
  refine van_der_corput_comparison huni ?_ ha
  filter_upwards [disjoint_eventually s] with k hk
  exact ⟨model T s u k w,fun N hN => (model_bound T s u k hs hu hwt hp hM hμ hN).trans
    (le_abs_self _),compare_lag T s u k hu hwt hs hk b hb
      (ih _ (reduced_proper s hs hb k) (descend s hs k hb hm))⟩

/-- Relative weak mixing for polynomial families, with arbitrary
bounded base weights. -/
theorem relative_pet (hw : WeakMix T) (hs : proper s D) : Averages T s := by
  generalize e : rank s D = w
  revert s
  apply (PET.weightLT_wellFounded D).induction w
  intro v ih t ht he
  apply averages_of_centered
  apply centered_step T t hw ht
  intro y hy hr
  rw [he] at hr
  exact ih _ hr y hy rfl

end Progressions.PSZ.Mix.Rel
