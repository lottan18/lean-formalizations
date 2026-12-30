import GroupIntersective.LevelMass

/-! Refinement of dense residue classes to step λ(q) in both
alternatives of Lemma 12.1. -/
noncomputable section
open Real Finset Polynomial
namespace GroupIntersective.Sparse

variable {q s : ℕ} [NeZero q] {X β : ℝ} {A : Finset ℤ}

def DenseFiber (A : Finset ℤ) (X : ℝ) (q : ℕ) (β : ℝ) : Prop :=
  ∃ b : ZMod q, β*(fiber (box X) b).card < ((fiber A b).card:ℝ)

omit [NeZero q] in
theorem fiber_refine [NeZero s] (hs : q ∣ s) (hd : DenseFiber A X q β) :
    DenseFiber A X s β := by
  obtain ⟨b,hb⟩ := hd
  let g := ZMod.castHom hs (ZMod q)
  let T := univ.filter fun c : ZMod s => g c = b
  have he (S : Finset ℤ) :
      ((fiber S b).card:ℝ) = ∑ c ∈ T, ((fiber S c).card:ℝ) := by
    have hh : fiber S b = S.filter fun n : ℤ => (n:ZMod s) ∈ T := by
      ext n
      simp [fiber,T]
    rw [hh,← sum_card_fiberwise_eq_card_filter _ _ (fun n : ℤ => (n:ZMod s)),Nat.cast_sum]
    rfl
  rw [he,he,mul_sum] at hb
  by_contra h
  exact hb.not_ge (sum_le_sum (fun c _ => le_of_not_gt fun hc => h ⟨c,hc⟩))

theorem fiber_to_block (hA : A ⊆ box X) (hx : 0 < X) (hβ : 0 ≤ β)
    (hd : DenseFiber A X q β) :
    ∃ (x : ℤ) (n : ℕ), 0 < n ∧ Progression X x q n ∧
      X/q-1 ≤ n ∧ β < density (pullback A x q n) n := by
  obtain ⟨b,hb⟩ := hd
  let S := fiber (box X) b
  have hq : 0 < q := NeZero.pos _
  have hsub : S ⊆ box X := filter_subset _ _
  have he : fiber A b = S ∩ A := by
    ext n; simp only [S,fiber,mem_filter,mem_inter]
    exact ⟨fun h => ⟨⟨hA h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  have hm : 0 < (fiber A b).card := Nat.cast_pos (α:=ℝ) |>.mp
    (lt_of_le_of_lt (mul_nonneg hβ (by positivity)) hb)
  have hn : 0 < S.card := hm.trans_le (card_le_card (he.le.trans inter_subset_left))
  obtain ⟨x,hx'⟩ := fiber_block b hx.le
  have hx'' : block x q S.card = S := hx'.symm
  refine ⟨x,S.card,hn,?_,?_,?_⟩
  · intro i hi
    apply hsub
    rw [← hx'']
    exact mem_image.mpr ⟨i,hi,rfl⟩
  · have hs := (abs_le.mp (Sieve.residue_count hq b hx.le)).1
    rw [← box_spanI,sub_zero] at hs
    unfold S fiber; linarith
  · rw [density,lt_div_iff₀ (Nat.cast_pos.mpr hn),← block_pullback A x hq,hx'',← he]
    exact hb

theorem dense_gain {h : ℤ[X]} (hi : IsIntersective h) {j : ℕ} {ε D d : ℝ}
    (hA : A ⊆ box X) (hx : 0 < X) (hd : 0 < d) (hd' : d ≤ 1)
    (hj : 1 ≤ j) (hj' : (j:ℝ) ≤ 2 * loss (density A X))
    (hsmall : 2*(scale hi q:ℝ) ≤ X)
    (hl : 2*(scale hi q:ℝ) ≤ exp (D * (loss (density A X))^(1+ε) * j))
    (hdense : DenseFiber A X q (2^j*density A X)) : SparseGain hi ε D d X A := by
  let : NeZero (scale hi q) := ⟨(scale_pos hi q).ne'⟩
  have hs : 0 < (scale hi q:ℝ) := by exact_mod_cast scale_pos hi q
  have ha : 0 ≤ density A X := by unfold density; positivity
  obtain ⟨x,n,hn,hP,hsize,hgain⟩ := fiber_to_block hA hx (by positivity)
    (fiber_refine (dvd_scale hi (NeZero.pos q)) hdense)
  refine ⟨q,n,x,NeZero.pos q,hn,hP,j,hj,hj',?_,?_⟩
  · rw [neg_mul,neg_mul,exp_neg,← div_eq_mul_inv]
    apply le_trans (div_le_div_of_nonneg_left hx.le (by positivity) hl)
    apply le_trans _ hsize
    field_simp
    linarith
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith : 1+d ≤ 2) _) ha).trans hgain.le

end GroupIntersective.Sparse
