import GroupIntersective.LocalGain

/-! Joining the short progression estimates, first within step λ(q),
then within each fixed residue modulo q, and finally across residues. -/
noncomputable section
open Real Finset GroupIntersective.Sieve
namespace GroupIntersective

def score (A : Finset ℤ) (X η : ℝ) (n : ℤ) :=
  (1+31/160*η)*density A X - (if n ∈ A then (1:ℝ) else 0)

theorem sum_score (A : Finset ℤ) (X η : ℝ) (S : Finset ℤ) :
    ∑ n ∈ S, score A X η n =
      31/160*η*density A X*S.card - signedMass A X S := by
  simp only [score,signedMass,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,
    sum_const,nsmul_eq_mul,mul_one]
  ring

theorem quiet_iff {A S : Finset ℤ} {X η ξ : ℝ} :
    quiet A X ξ η S ↔ ‖fourierSum S (balanced A X) ξ‖ ≤ ∑ n ∈ S, score A X η n := by
  rw [sum_score,le_sub_iff_add_le]
  rfl

theorem quiet_union {A S T : Finset ℤ} {X ξ η : ℝ}
    (h : Disjoint S T) (hS : quiet A X ξ η S) (hT : quiet A X ξ η T) :
    quiet A X ξ η (S ∪ T) := by
  rw [quiet_iff,fourierSum,sum_union h,sum_union h]
  exact (norm_add_le _ _).trans (add_le_add (quiet_iff.mp hS) (quiet_iff.mp hT))

theorem quiet_refine {A S : Finset ℤ} {X ξ η : ℝ} (s : ℕ) [NeZero s]
    (h : ∀ c : ZMod s, quiet A X ξ η (fiber S c)) : quiet A X ξ η S := by
  rw [quiet_iff,fourierSum,← fiber_sum _ s,← fiber_sum S s (score A X η)]
  exact (norm_sum_le _ _).trans (sum_le_sum fun c _ => quiet_iff.mp (h c))

theorem quiet_coarsen {A S : Finset ℤ} {X ξ η : ℝ} {s q : ℕ} [NeZero s] [NeZero q]
    (hs : q ∣ s) (h : ∀ c : ZMod s, quiet A X ξ η (fiber S c)) (b : ZMod q) :
    quiet A X ξ η (fiber S b) := by
  apply quiet_refine s
  intro c
  let g := ZMod.castHom hs (ZMod q)
  have hc (n : ℤ) (hn : (n:ZMod s) = c) : (n:ZMod q) = g c := by rw [← hn,map_intCast]
  by_cases hcb : g c = b
  · have he : fiber (fiber S b) c = fiber S c := by
      ext n
      simp only [fiber,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(hc n h.2).trans hcb⟩,h.2⟩⟩
    rw [he]; exact h c
  · have he : fiber (fiber S b) c = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      simp only [fiber,mem_filter] at hn
      exact hcb ((hc n hn.2).symm.trans hn.1.2)
    rw [he,quiet_iff]
    simp [fourierSum]

theorem quiet_l1 {A : Finset ℤ} {X ξ η : ℝ} {q : ℕ} [NeZero q]
    (hx : 0 < X) (hA : A ⊆ box X) (hη : 0 < η)
    (h : ∀ b : ZMod q, quiet A X ξ η (fiber (box X) b)) :
    (∑ b : ZMod q, ‖fourierSum (fiber (box X) b) (balanced A X) ξ‖) ≤
      31/160*η*density A X*X := by
  apply (sum_le_sum (fun b _ => quiet_iff.mp (h b))).trans
  rw [fiber_sum,sum_score,signedMass,inter_eq_right.mpr hA]
  have ha : 0 ≤ density A X := by unfold density; positivity
  have he : density A X * X = A.card := div_mul_cancel₀ _ hx.ne'
  linarith only [he,mul_le_mul_of_nonneg_left (box_card_le hx.le) ha,
    mul_le_mul_of_nonneg_left (box_card_le hx.le)
      (show 0 ≤ 31/160*η*density A X by positivity)]

theorem quiet_class {A : Finset ℤ} {X ξ η : ℝ} {q : ℕ} [NeZero q]
    (hx : 0 < X) (hη : η < 1) (hq : 3*(q:ℝ) ≤ X) {b : ZMod q}
    (h : quiet A X ξ η (fiber (box X) b)) :
    ‖fourierSum (fiber (box X) b) (balanced A X) ξ‖ ≤ 5*density A X*X/q := by
  let S := fiber (box X) b
  let α := density A X
  have ha : 0 ≤ α := by unfold α density; positivity
  have hq0 : 0 < q := NeZero.pos _
  have hs : (S.card:ℝ) ≤ X/q+1 := by
    have hh := (abs_le.mp (residue_count hq0 b hx.le)).2
    rw [← box_spanI,sub_zero] at hh
    exact sub_le_iff_le_add'.mp hh
  have hs' : (S.card:ℝ) ≤ 2*(X/q) := by
    have hge : 1 ≤ X/q := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hh : ‖fourierSum S (balanced A X) ξ‖ + (((S ∩ A).card:ℝ)-α*S.card) ≤
      31/160*η*α*S.card := h
  calc
    _ ≤ 2*α*S.card := by
      change ‖fourierSum S (balanced A X) ξ‖ ≤ _
      linarith only [hh,Nat.cast_nonneg (α:=ℝ) (S ∩ A).card,
        mul_le_mul_of_nonneg_right (show 31/160*η ≤ 1 by linarith)
          (show 0 ≤ α*S.card by positivity)]
    _ ≤ 5*α*(X/q) := by linarith [mul_le_mul_of_nonneg_left hs' ha,show 0 ≤ α*(X/q) by positivity]
    _ = _ := by unfold α; ring

end GroupIntersective
