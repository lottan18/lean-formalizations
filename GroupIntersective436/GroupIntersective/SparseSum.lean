import GroupIntersective.Interpolate

/-! Summing (12.9) in the order given after Lemma 12.1. The fixed
constant W in B = WL^(1+ε) can be taken equal to one by making the
density cutoff sufficiently small. The ratio still tends to zero
since ρ(2+ε) > 1. -/
noncomputable section
open Real Finset Filter
open scoped Topology
namespace GroupIntersective.Sparse

variable {ε L b M D B ξ : ℝ} {d t : ℕ} {P : Finset (ℕ × ℕ)} {A : Finset ℤ}

theorem geometric_sum (s : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    ∑ n ∈ s, x^n ≤ (1-x)⁻¹ := by
  have h := hasSum_geometric_of_lt_one hx hx'
  exact (h.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq h.tsum_eq

theorem positive_geometric_sum (s : Finset ℕ) (hs : ∀ n ∈ s, 1 ≤ n)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    ∑ n ∈ s, x^n ≤ 2*x := by
  have h := geometric_sum (insert 0 s) hx (by linarith)
  rw [sum_insert (by intro hz; have := hs 0 hz; omega),pow_zero] at h
  have hb : (1-x)⁻¹ ≤ 1+2*x := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-x)]
    nlinarith
  linarith

theorem sum_bands (he : 0 < ε) (s : Finset (Fin d → ℕ)) :
    ∑ v ∈ s, ∏ i : Fin d, (tailRatio ε)^(v i) ≤ ((1-tailRatio ε)⁻¹)^d := by
  let T := fun i : Fin d => s.image (fun v => v i)
  have hs : s ⊆ Fintype.piFinset T := fun v hv =>
    Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem (fun v => v i) hv)
  have hp : 0 < tailRatio ε := exp_pos _
  apply (sum_le_sum_of_subset_of_nonneg hs
    (fun v _ _ => prod_nonneg fun _ _ => by positivity)).trans
  rw [← prod_univ_sum T (fun _ i => (tailRatio ε)^i)]
  apply le_trans (b:=∏ _i : Fin d, (1-tailRatio ε)⁻¹)
  · exact prod_le_prod₀ (fun i _ => sum_nonneg (fun _ _ => by positivity))
      (fun i _ => geometric_sum _ hp.le (tailRatio_lt he))
  · simp

theorem small_step_ratio (he : 0 < ε) :
    Tendsto (stepRatio ε) atTop (𝓝 0) := by
  unfold stepRatio rate
  simpa only [mul_zero,zero_mul] using
    ((tendsto_rpow_neg_atTop (saving_pos he)).const_mul (8192:ℝ)).mul_const
      (1-tailRatio ε)⁻¹

theorem sum_classes (he : 0 < ε) (hL : 0 < L) (hM : 0 ≤ M)
    (hall : ∀ s ⊆ P, s.Nonempty → ∀ v : Fin d → ℕ, (∀ z ∈ s, bands B d z.1 = v) →
      weighted ε A ξ s ≤ qDecay 2 (ε/6) t * M * (rate ε L)^d *
        ∏ i : Fin d, (tailRatio ε)^(v i)) :
    weighted ε A ξ P ≤ qDecay 2 (ε/6) t * M * (stepRatio ε L)^d := by
  let f := fun z : ℕ × ℕ => bands B d z.1
  rw [weighted,← sum_fiberwise_of_maps_to (s:=P) (t:=P.image f) (g:=f)
    (fun _ hz => mem_image_of_mem _ hz)]
  apply le_trans (b:=∑ v ∈ P.image f, qDecay 2 (ε/6) t * M * (rate ε L)^d *
    ∏ i : Fin d, (tailRatio ε)^(v i))
  · apply sum_le_sum
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact hall (P.filter fun x => f x = f z) (filter_subset _ _) ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩ _
      (fun _ h => (mem_filter.mp h).2)
  rw [← mul_sum,stepRatio,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_bands he _)
    (by unfold qDecay rate; positivity)

theorem sum_degrees (he : 0 < ε) (hL : 0 < L) (hM : 0 ≤ M)
    (hr : stepRatio ε L ≤ 1/2) (hp : P ⊆ high D B) (ht : ∀ z ∈ P, star z.1 = t)
    (hall : ∀ (d : ℕ), 1 ≤ d → ∀ s ⊆ high D B, s.Nonempty →
      (∀ z ∈ s, InClass D B t d z) →
      weighted ε A ξ s ≤ qDecay 2 (ε/6) t * M * (stepRatio ε L)^d) :
    weighted ε A ξ P ≤ qDecay 2 (ε/6) t * M * (2*stepRatio ε L) := by
  let f := fun z : ℕ × ℕ => kappa z.1 B - 1
  have hf (d : ℕ) (hd : d ∈ P.image f) : 1 ≤ d := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    have h := (mem_filter.mp (hp hz)).2
    unfold f kappa
    unfold kappa at h
    omega
  have hs : 0 ≤ stepRatio ε L := by
    have h := sub_pos.mpr (tailRatio_lt he)
    unfold stepRatio rate
    positivity
  rw [weighted,← sum_fiberwise_of_maps_to (s:=P) (t:=P.image f) (g:=f)
    (fun _ hz => mem_image_of_mem _ hz)]
  apply le_trans (b:=∑ d ∈ P.image f, qDecay 2 (ε/6) t * M * (stepRatio ε L)^d)
  · apply sum_le_sum
    intro d hd
    have h := hf d hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    apply hall _ h (P.filter fun x => f x = f z) ((filter_subset _ _).trans hp) ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
    intro x hx
    obtain ⟨hx,heq⟩ := mem_filter.mp hx
    exact ⟨(mem_filter.mp (hp hx)).1,ht x hx,heq⟩
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (positive_geometric_sum _ hf hs hr)
    (by unfold qDecay; positivity)

theorem sum_high (he : 0 < ε) (he' : ε < 6) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ (A : Finset ℤ) (ξ D B M : ℝ), 0 ≤ M →
    (∀ (t d : ℕ), t ≠ 0 → 1 ≤ d → ∀ s ⊆ high D B, s.Nonempty →
      (∀ z ∈ s, InClass D B t d z) →
      weighted ε A ξ s ≤ qDecay 2 (ε/6) t * M * (stepRatio ε L)^d) →
    weighted ε A ξ (high D B) ≤ b/8 * M := by
  have hσ : 1 < sigma ε * 3 := by
    rw [sigma,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨K,hK⟩ := cube_uniform hσ
  have hg := small_step_ratio he
  have ht : Tendsto (fun L => K * (2*stepRatio ε L)) atTop (𝓝 0) := by
    simpa using (hg.const_mul 2).const_mul K
  filter_upwards [eventually_gt_atTop 0,hg.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    ht.eventually_lt_const (by positivity : 0 < b/8)] with L hL hr hsmall
  intro A ξ D B M hM hall
  let H := high D B
  have hs : 0 ≤ stepRatio ε L := by
    have h := sub_pos.mpr (tailRatio_lt he)
    unfold stepRatio rate
    positivity
  rw [weighted,← sum_fiberwise_of_maps_to (s:=H) (t:=cubeParts H) (g:=fun z => star z.1)
    (fun _ hz => mem_image_of_mem _ hz)]
  apply le_trans (b:=∑ t ∈ cubeParts H, qDecay 2 (ε/6) t * M * (2 * stepRatio ε L))
  · apply sum_le_sum
    intro t ht'
    exact sum_degrees (P:=part H t) he hL hM hr.le (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
      (hall t · (cube_mem ht').1)
  have hsum : ∑ t ∈ cubeParts H, qDecay 2 (ε/6) t ≤ K := by
    simpa only [qDecay,Nat.cast_ofNat,sigma,neg_div] using
      hK (cubeParts H) (fun _ h => cube_mem h)
  rw [← sum_mul,← sum_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hsum
    (by positivity : 0 ≤ 2*stepRatio ε L)).trans hsmall.le) hM

end GroupIntersective.Sparse
