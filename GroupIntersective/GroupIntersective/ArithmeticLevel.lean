import GroupIntersective.LevelHolder
import GroupIntersective.LevelNumerics
import GroupIntersective.FiberBudget

/-! Green–Sawhney's induction on the degree. For each previously
differentiated coordinate we keep the multiplier q·1_{x=r}−1 inside
the summand, expanding its absolute majorant only for the mass bound.
This is the inclusion-exclusion over restricted progressions without
a change of variables or successive renormalizations of the interval. -/
noncomputable section
open Finset Real
open scoped Classical
namespace GroupIntersective.GS

variable {Q S U : Finset ℕ} {f : ℤ → ℂ} {X α : ℝ} {z : Point} {d m : ℕ}

theorem restricted_patch (h : Disjoint S U) (X : ℝ) (f : ℤ → ℂ) (z y : Point) :
    (fun n => restricted X f S z n * (kernel U n y:ℂ)) =
      restricted X f (S ∪ U) (patch U z y) := by
  funext n
  simp only [restricted,kernel_union h,Complex.ofReal_mul,mul_assoc]

theorem restricted_deriv (h : U ⊆ Q \ S) (k : U.card ≤ d) (X : ℝ) (f : ℤ → ℂ)
    (z y : Point) :
    deriv (layer (box X) (restricted X f S z) d) (Q \ S) U y =
      mass (layer (box X) (restricted X f (S ∪ U) (patch U z y)) (d-U.card)) (Q \ (S ∪ U)) := by
  have hu : Disjoint S U := disjoint_sdiff.mono_right h
  rw [layer_deriv _ _ _ _ k,restricted_patch hu,sdiff_sdiff_left]
  rfl

theorem Flat.finish (h : Flat α X Q f) (hs : S ⊆ Q) (hz : ∀ i ∈ S, z i < i)
    (hd : 1 ≤ d) (hl : (S.card:ℝ)+d ≤ loss α / 128)
    (hm : 8 ≤ m) (hi : loss α ≤ (d:ℝ)*m)
    (hu : (d:ℝ)*m ≤ (129/128)*loss α)
    (hN : ceiling α S.card d < mass (layer (box X) (restricted X f S z) d) (Q \ S))
    (hg : ∀ U ⊆ Q \ S, ∀ y ∈ grid U,
      deriv (layer (box X) (restricted X f S z) d) (Q \ S) U y ≤
        (1/(64*(m:ℝ)))^U.card * mass (layer (box X) (restricted X f S z) d) (Q \ S)) :
    False := by
  let g := restricted X f S z
  have hp : ∀ i ∈ Q \ S, 0 < i := fun i hi => h.positive i (mem_sdiff.mp hi).1
  have hL : (d:ℝ) ≤ loss α / 128 := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hb := budget_pos h.pos S.card
  have hsum : ∑ n ∈ box X, ‖g n‖ ≤ budget α S.card :=
    h.restricted_sum hs (by linarith [h.loss_pos,Nat.cast_nonneg (α := ℝ) d]) hz
  have hsize : lengthScale α X ^ (2*S.card+6*d*m) ≤ X := by
    apply scale_pow h.size h.loss_pos
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) d,h.loss_pos]
  have hiq : S ∪ (Q \ S) ⊆ Q := union_subset hs sdiff_subset
  have hcompare := transfer h.Xpos (scale_ge h.size h.loss_pos)
    (fun i hi => h.positive i (hiq hi)) (h.cop.mono hiq) (fun i hi => h.small i (hiq hi))
    disjoint_sdiff hz hb hsize hsum (h.restricted_le S z)
  have hhc := hypercontractive (layer_centered _ _ _) (layer_homogeneous _ _ _) hm hp hg
  apply close_level h.pos hd hL hi hu (by omega) hN
  refine (mass_holder hp (show 1 ≤ 2*m by omega) d hsum).trans ?_
  exact mul_le_mul_of_nonneg_left (hcompare.trans
    (mul_le_mul_of_nonneg_left (add_le_add hhc le_rfl) (by positivity))) (by positivity)

theorem Flat.induction_bound (h : Flat α X Q f) (hs : S ⊆ Q)
    (hz : ∀ i ∈ S, z i < i) (hl : (S.card:ℝ)+d ≤ loss α / 128) :
    mass (layer (box X) (restricted X f S z) d) (Q \ S) ≤ ceiling α S.card d := by
  induction d using Nat.strong_induction_on generalizing S z with
  | h d ih =>
    by_cases hd : d = 0
    · subst d
      have hm := h.restricted_sum hs (by push_cast at hl; linarith [h.loss_pos]) hz
      rw [mass_zero]
      simp only [ceiling,pow_zero,mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans hm) _
    have hd' : 1 ≤ d := by omega
    obtain ⟨hm,hi,hu⟩ := order_spec hd' (by linarith [Nat.cast_nonneg (α := ℝ) S.card]) (α := α)
    by_contra! hN
    apply h.finish hs hz hd' hl hm hi hu hN
    intro U ht y hy
    by_cases hk : d < U.card
    · rw [deriv_zero (layer_homogeneous _ _ _) hk]
      exact mul_nonneg (by positivity) (mass_nonneg _ _)
    have hkd : U.card ≤ d := le_of_not_gt hk
    rw [restricted_deriv ht hkd]
    rcases U.eq_empty_or_nonempty with he|hne
    · subst U
      simp
    have hsu : Disjoint S U := disjoint_sdiff.mono_right ht
    have hsy : ∀ i ∈ S ∪ U, patch U z y i < i := by
      intro i hi
      rcases mem_union.mp hi with hs|hu
      · simpa [patch,disjoint_left.mp hsu hs] using hz i hs
      · simpa [patch,hu] using (mem_grid.mp hy).1 i hu
    have hl' : ((S ∪ U).card:ℝ) + (↑(d-U.card):ℝ) ≤ loss α / 128 := by
      rw [card_union_of_disjoint hsu,Nat.cast_add,Nat.cast_sub hkd]
      linarith
    refine (ih (d-U.card) (Nat.sub_lt hd' (card_pos.mpr hne))
      (union_subset hs (ht.trans sdiff_subset)) hsy hl').trans ?_
    rw [card_union_of_disjoint hsu]
    exact (ceiling_deriv h.loss_pos (by omega) hu S.card hkd).trans
      (mul_le_mul_of_nonneg_left hN.le (by positivity))

end GroupIntersective.GS
