import GroupIntersective.NoGain

/-! Lemma 5.4. Foliation into residue classes for (5.11) and the
orthogonality calculation for (5.12), as in Green–Sawhney, Lemma 6.2. -/
noncomputable section
open Real Polynomial Finset
namespace GroupIntersective

theorem gain_single {A : Finset ℤ} {X ξ η : ℝ} {q : ℕ} [NeZero q] (a : ℤ)
    (hx : 0 < X) (hA : A ⊆ box X) (ha : 0 < density A X) (hη : 0 < η)
    (h : ∀ b : ZMod q, quiet A X ξ η (fiber (box X) b))
    (hbig : η*density A X*X ≤ ‖balancedHat A X (a/(q:ℝ)+ξ)‖) : False := by
  rw [balancedHat,fourier_fiber] at hbig
  have hh := hbig.trans (norm_sum_le _ _)
  simp only [norm_mul,residuePhase,e_norm,mul_one] at hh
  linarith only [hh.trans (quiet_l1 hx hA hη h),show 0 < η*density A X*X by positivity]

theorem gain_energy {A : Finset ℤ} {X ξ η : ℝ} {q : ℕ} [NeZero q]
    (hx : 0 < X) (hA : A ⊆ box X) (ha : 0 < density A X) (hη : 0 < η)
    (hη' : η < 1) (hq : 3*(q:ℝ) ≤ X)
    (h : ∀ b : ZMod q, quiet A X ξ η (fiber (box X) b))
    (hbig : η*density A X^2*X^2 ≤ ∑ a ∈ range q, ‖balancedHat A X (a/(q:ℝ)+ξ)‖^2) : False := by
  let α := density A X
  let U := fun b : ZMod q => ‖fourierSum (fiber (box X) b) (balanced A X) ξ‖
  have hq0 : 0 < q := NeZero.pos _
  have hu (b : ZMod q) : U b ≤ 5*α*X/q := quiet_class hx hη' hq (h b)
  have hnorm : (∑ b, U b) ≤ 31/160*η*α*X := quiet_l1 hx hA hη h
  rw [balancedHat,fourier_fiber_energy] at hbig
  have hle : η*α^2*X^2 ≤ 5*α*X*(31/160*η*α*X) := calc
    _ ≤ q * ∑ b, U b^2 := hbig
    _ ≤ q * ∑ b, 5*α*X/q * U b := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro b _
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hu b) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum,← mul_assoc,mul_div_cancel₀ _ (by positivity)]
      exact mul_le_mul_of_nonneg_left hnorm (by positivity)
  linarith only [hle,show 0 < η*α^2*X^2 by positivity]

theorem zero_gain {A : Finset ℤ} {X ξ η : ℝ} {s : ℕ} [NeZero s]
    (hx : 1 ≤ X) (ha : density A X = 0) (hη : 0 < η) (hη' : η < 1) :
    HasGain A s X ξ η := by
  have hx0 : 0 < X := by linarith
  let S := fiber (box X) (1:ZMod s)
  have hs : S.Nonempty := ⟨1,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_rfl,Int.le_floor.mpr (by simpa)⟩,by simp⟩⟩
  obtain ⟨x,he⟩ := fiber_block (1:ZMod s) hx0.le
  refine ⟨x,S.card,card_pos.mpr hs,?_,Nat.ceil_le.mp (minLength_le hx0 hη hη' _ hs),?_⟩
  · intro y hy
    have hmem : x+s*y ∈ block x s S.card := mem_image.mpr ⟨y,hy,rfl⟩
    exact (mem_filter.mp (he.symm ▸ hmem)).1
  · rw [ha,mul_zero]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem lemma_5_4 : Lemma_5_4 := by
  refine ⟨1/1024,by norm_num,?_⟩
  intro h hi X A η q ξ hx hA hη hη' hq α F hor
  have hx0 : 0 < X := by linarith
  have ha : 0 ≤ α := by unfold α density; positivity
  let : NeZero q := ⟨hq.ne'⟩
  let : NeZero (scale hi q) := ⟨(scale_pos hi q).ne'⟩
  change HasGain A (scale hi q) X ξ η
  rcases ha.eq_or_lt with hzero|ha
  · exact zero_gain hx hzero.symm hη hη'
  by_contra hn
  have hb := quiet_coarsen (dvd_scale hi hq) (no_gain hx0 hη hη' hn)
  rcases hor with ⟨a,hbig⟩|⟨hq',hbig⟩
  · exact gain_single a hx0 hA ha hη hb hbig
  · exact gain_energy hx0 hA ha hη hη' hq' hb hbig

theorem theorem_1_1_of_sparse_inputs (hA : Sieve.FundamentalLemma)
    (hw : Lemma_8_1)
    (hB : ∀ (h : ℤ[X]) (hi : IsIntersective h), 2 ≤ h.natDegree → PositiveShape h →
      Theorem_B_ii hi)
    (hmajor : ∀ (h : ℤ[X]) (hi : IsIntersective h), 2 ≤ h.natDegree → PositiveShape h →
      ∀ w : ℝ → ℝ, SmoothWeight w → Lemma_9_1 hi w)
    (hsparse : ∀ (h : ℤ[X]) (hi : IsIntersective h), 2 ≤ h.natDegree → PositiveShape h →
      ∀ ε : ℝ, 0 < ε → SparseFourier hi ε) : Theorem_1_1 :=
  theorem_1_1_of_sparse lemma_5_4 hA hw hB hmajor hsparse

end GroupIntersective
