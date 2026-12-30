import GroupIntersective.Physical

/-! Lemma 10.3. Select n by weighted pigeonholing and retain the
terminal interval of length f(n). -/
noncomputable section
open Real Polynomial Finset Filter GroupIntersective.Sieve
open scoped Classical
namespace GroupIntersective

theorem prefix_pigeonhole {S : Finset ℤ} {D P : ℤ → ℝ} {J α X : ℝ}
    (hx : 0 < X) (ha : 0 ≤ α) (hj : 0 < J) (hd : ∀ n ∈ S, 0 < D n)
    (hs : |J*(∑ n ∈ S, D n)-X/2| ≤ (1/256)*X)
    (hw : J*(∑ n ∈ S, D n * P n) ≤ α*X^2/128) :
    ∃ n ∈ S, P n ≤ α*X/63 := by
  have ht : 63*X/128 ≤ J*(∑ n ∈ S, D n) := by linarith [(abs_le.mp hs).1]
  have hne : S.Nonempty := by
    by_contra! h
    rw [h,sum_empty,mul_zero] at ht
    linarith
  by_contra! hn
  have hle : (∑ n ∈ S, D n)*(α*X/63) < ∑ n ∈ S, D n * P n := by
    rw [sum_mul]
    exact sum_lt_sum_of_nonempty hne fun n h => mul_lt_mul_of_pos_left (hn n h) (hd n h)
  have hh := (mul_lt_mul_of_pos_left hle hj).trans_le hw
  have hb := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ α*X/63)
  linarith

theorem terminal_interval {X : ℝ} (hx : 0 < X) {A : Finset ℤ} (hA : A ⊆ box X)
    {m : ℤ} (hm : X/4 < (m:ℝ)) (hm' : (m:ℝ) ≤ 3*X/4)
    (hp : ((A ∩ box (X-m)).card:ℝ) ≤ density A X*X/63) :
    ∃ (x : ℤ) (n : ℕ), 0 < n ∧ Progression X x 1 n ∧ X/4 ≤ n ∧
      5/4*density A X ≤ density (pullback A x 1 n) n := by
  have hm0 : 0 < m := by exact_mod_cast (show 0 < (m:ℝ) by linarith)
  have hn : (m.toNat:ℤ) = m := Int.toNat_of_nonneg hm0.le
  have hn' : (m.toNat:ℝ) = m := by exact_mod_cast hn
  let x := ⌊X⌋-m
  have hmx : m ≤ ⌊X⌋ := Int.le_floor.mpr (by linarith)
  have hpr : Progression X x 1 m.toNat := by
    intro y hy
    simp only [mem_Icc,hn] at hy
    simp only [box,mem_Icc,Nat.cast_one,one_mul,x]
    omega
  refine ⟨x,m.toNat,by omega,hpr,hm.le.trans_eq hn'.symm,?_⟩
  have hs : A \ (A ∩ box (X-m)) ⊆ (pullback A x 1 m.toNat).image (fun y => x+y) := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hz
    have hl : z ∉ box (X-m) := fun h => hb (mem_inter.mpr ⟨ha,h⟩)
    simp only [box,mem_Icc,Int.floor_sub_intCast] at hl
    have hz' := mem_Icc.mp (hA ha)
    refine mem_image.mpr ⟨z-x,?_,by omega⟩
    simp only [pullback,mem_filter,mem_Icc,hn,Nat.cast_one,one_mul,add_sub_cancel]
    unfold x
    exact ⟨by omega,by convert ha using 1⟩
  have hc := (card_le_card hs).trans card_image_le
  have hcard : (A.card:ℝ) ≤ ((pullback A x 1 m.toNat).card:ℝ) + ((A ∩ box (X-m)).card:ℝ) := by
    have hc' := card_sdiff_add_card_eq_card (inter_subset_left (s₁:=A) (s₂:=box (X-m)))
    exact_mod_cast (show A.card ≤ (pullback A x 1 m.toNat).card + (A ∩ box (X-m)).card by omega)
  have ha : 0 ≤ density A X := by unfold density; positivity
  have he : density A X*X = (A.card:ℝ) := div_mul_cancel₀ _ hx.ne'
  have hl : (m.toNat:ℝ) ≤ 3*X/4 := hn'.trans_le hm'
  have hn0 : 0 < (m.toNat:ℝ) := hn'.symm ▸ (show 0 < (m:ℝ) by linarith)
  conv_rhs => rw [density]
  rw [le_div_iff₀ hn0]
  linarith [mul_le_mul_of_nonneg_left hl ha]

theorem lemma_10_3 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hw : SmoothWeight w) (hA : FundamentalLemma)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (Y : ℝ) (A : Finset ℤ), 0 < ℓ →
      (ℓ:ℝ) ≤ weylCutoff ε X → 0 < Y → A ⊆ box X →
      let f := auxiliary hi ℓ
      let U := sieveCutoff X
      evalR f Y = X →
      density A X*X^2/256 < physical A X (weight w f U X Y) ∨
      ∃ (x : ℤ) (n : ℕ), 0 < n ∧ Progression X x 1 n ∧ X/4 ≤ n ∧
        5/4*density A X ≤ density (pullback A x 1 n) n := by
  filter_upwards [eventually_gt_atTop 0,endpoint_bounds hi hk hs he,auxiliary_small hi hk he,
    equation_10_9 hi hk hs hA he (by norm_num : (0:ℝ)<1/256)]
    with X hx hend hsmall hbound
  intro ℓ Y A hℓ hle hy hsub f U heq
  have hy2 := (hend ℓ Y hℓ hle hy heq).1
  obtain ⟨u,v,hu,huv,hv,hu',hv'⟩ := middle_points hi hs hℓ hx (by linarith : 1 ≤ Y)
    heq (hsmall ℓ hℓ hle)
  by_cases h : density A X*X^2/256 < physical A X (weight w f U X Y)
  · exact Or.inl h
  right
  have hJ : 0 < J f U := J_pos (by unfold f; rwa [auxiliary_degree hi hℓ]) U
  let S := (spanI u v).filter (W f U)
  have hd (n : ℤ) (hn : n ∈ S) : 0 < Dweight f n :=
    (signed_terms hi hs hℓ (middle_mem hi hs hℓ hu.le hv hu' hv' hn).1).2
  have hb := hbound ℓ Y u v hℓ hle hu.le huv hv heq hu' hv'
  have hphysical := equation_10_8 hi hk hs hw hℓ hx hu.le hv hu' hv' A hsub (not_lt.mp h)
  obtain ⟨n,hn,hp⟩ := prefix_pigeonhole hx (show 0 ≤ density A X by unfold density; positivity)
    hJ hd hb (P:=prefixCard A X f) hphysical
  obtain ⟨_,hm,hm'⟩ := middle_mem hi hs hℓ hu.le hv hu' hv' hn
  exact terminal_interval hx hsub hm hm' hp

end GroupIntersective
