import FunctionFieldBourgain.Frame

/-! Section 8. Exact decomposition of the difference Mₙ−Cₙ into
a minor-arc term and the degree-indexed outer frames. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {r : ι → ℕ}

theorem inner_weyl (hr : ∀ i, 0 < r i) {β : ι → Torus F} {n : ℕ}
    (h : InBox (widths r n) β) : weyl r n β = 1 := by
  have hu (f) (hf : f ∈ ball F n) : phase β (momentCurve r f) = 1 := by
    apply phase_trivial h
    have hz : (0 : ι → F[X]) ∈ box F r n := Fintype.mem_piFinset.mpr fun _ =>
      mem_ball.mpr (by rw [Pi.zero_apply,degree_zero]; exact WithBot.bot_lt_coe _)
    have ha := box_add_curve hr (le_refl n) hz hf
    rw [zero_add] at ha
    exact ha
  rw [weyl,sum_congr rfl hu,sum_const,nsmul_eq_mul,card_ball,Nat.cast_pow,mul_one,
      inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]

theorem wide_of_inner {α : ι → Torus F} {n : ℕ} (h : InBox (widths r n) α) :
    InBox (wide r n) α := fun i => (h i).mono (Nat.sub_le _ _)

def outerTerm (r : ι → ℕ) (s n : ℕ) (α : ι → Torus F) :=
  if start r s ≤ n ∧ Hit s (wide r n) α then weyl r n α else 0

theorem outer_partition (hr : ∀ i, 0 < r i) {n M : ℕ} (hn : n ≤ M)
    (α : ι → Torus F) :
    weyl r n α = minorSymbol r n α + ∑ s ∈ range M, outerTerm r s n α := by
  unfold minorSymbol
  split
  · rename_i h
    obtain ⟨s,hs,β,hb,hb'⟩ := h
    have ht := start_ge r s
    rw [zero_add,sum_eq_single_of_mem s (mem_range.mpr (by omega))]
    · rw [outerTerm,if_pos ⟨hs,β,hb,hb'⟩]
    · intro t _ ht'
      apply if_neg
      rintro ⟨ht,γ,hc,hc'⟩
      exact ht' (unique_major hr ht hs hc hb hc' hb').2
  · rename_i h
    rw [sum_eq_zero,add_zero]
    exact fun s _ => if_neg (fun hs => h ⟨s,hs⟩)

theorem frame_formula (hr : ∀ i, 0 < r i) (s n : ℕ)
    {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) (α : ι → Torus F) :
    outerTerm r s n α * hat g α =
    hat (majorPiece r s n g) α + frameSymbol r s n α * hat g α := by
  unfold outerTerm frameSymbol Frame majorPiece piece
  by_cases hs : start r s ≤ n
  · rw [if_pos hs]
    by_cases hi : Hit s (widths r n) α
    · obtain ⟨β,hb,h⟩ := hi
      have ho : Hit s (wide r n) α := ⟨β,hb,wide_of_inner h⟩
      rw [if_pos ⟨hs,ho⟩,if_neg (fun hn => hn.2.2 ⟨β,hb,h⟩),zero_mul,add_zero,
        hat_active (widths_ge hr hs) _ hg hb h,major_arc hr hs hb (wide_of_inner h),
        inner_weyl hr h,mul_one]
    · rw [hat_inactive _ hg hi,zero_add]
      simp [hs,hi]
  · simp [hs,hat]

theorem model_finite (r : ι → ℕ) (n : ℕ) {g : (ι → F[X]) → ℂ}
    (hg : HasFiniteSupport g) : HasFiniteSupport (majorModel r g n) :=
  HasFiniteSupport.sum (f:=fun s => majorPiece r s n g)
    (fun _s => piece_finite _ _ _ _ hg) (range n)

theorem model_hat (r : ι → ℕ) {n M : ℕ} (hn : n ≤ M)
    {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) (α : ι → Torus F) :
    hat (majorModel r g n) α = ∑ s ∈ range M, hat (majorPiece r s n g) α := by
  have hh (s : ℕ) (_ : s ∈ range n) :
      Summable (fun x => majorPiece r s n g x * phase α (-x)) :=
    summable_of_hasFiniteSupport
      ((piece_finite r s (weyl r s) n hg).mul_left (fun x => phase α (-x)))
  simp only [hat,majorModel,sum_mul]
  rw [Summable.tsum_finsetSum hh]
  refine sum_subset (range_mono hn) ?_
  intro s _ hs
  rw [mem_range] at hs
  have ht := start_ge r s
  simp [majorPiece,piece,show ¬ start r s ≤ n by omega]

theorem decomposition (hr : ∀ i, 0 < r i) {n M : ℕ} (hn : n ≤ M)
    {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) (α : ι → Torus F) :
    hat (discreteAvg r g n - majorModel r g n) α =
      (minorSymbol r n α + ∑ s ∈ range M, frameSymbol r s n α) * hat g α := by
  rw [hat_sub (discrete_finite _ _ hg) (model_finite _ _ hg),hat_discrete _ _ hg,
    model_hat _ hn hg,outer_partition hr hn α,add_mul,sum_mul]
  simp_rw [frame_formula hr _ _ hg α]
  rw [sum_add_distrib,add_mul,sum_mul]
  abel

end FunctionFieldBourgain
