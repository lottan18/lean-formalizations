import FunctionFieldBourgain.Interpolation

/-! Appendix A. Specialization to boxes with spacing Q, including Q = Q_s. -/
noncomputable section
namespace FunctionFieldBourgain
open Finset Polynomial
open scoped ENNReal Classical
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

theorem countable_poly (F : Type*) [Field F] [Fintype F] : Countable F[X] := by
  apply Set.countable_univ_iff.mp
  apply Set.Countable.mono _ (Set.countable_iUnion fun n => (ball F n).countable_toSet)
  intro f _
  apply Set.mem_iUnion.mpr
  exact ⟨f.natDegree+1,mem_ball.mpr (degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)))⟩

def scaledBox (Q : F[X]) (r : ι → ℕ) (n : ℕ) :=
  Fintype.piFinset fun i => ball F (r i * n - Q.natDegree)

def scaleBy (Q : F[X]) (a : ι → F[X]) (i : ι) := Q * a i

omit [Fintype F] [Fintype ι] in
theorem scaleBy_injective {Q : F[X]} (hq : Q ≠ 0) :
    Function.Injective (scaleBy (ι:=ι) Q) :=
  fun _ _ h => funext fun i => mul_left_cancel₀ hq (congrFun h i)

def linearBoxes (Q : F[X]) (r : ι → ℕ) : NestedBoxes (ι → F[X]) where
  B n := (scaledBox Q r n).image (scaleBy Q)
  zero n := by
    refine mem_image.mpr ⟨0,Fintype.mem_piFinset.mpr (fun i => mem_ball.mpr ?_),?_⟩
    · simp
    · ext i; simp [scaleBy]
  sub n u v hu hv := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨a-b,Fintype.mem_piFinset.mpr ?_,?_⟩
    · intro i
      exact mem_ball.mpr ((degree_sub_le _ _).trans_lt (max_lt
        (mem_ball.mp (Fintype.mem_piFinset.mp ha i)) (mem_ball.mp (Fintype.mem_piFinset.mp hb i))))
    · funext i; exact mul_sub _ _ _
  mono m n hm := by
    apply image_mono
    intro a ha
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_ball.mpr ((mem_ball.mp (Fintype.mem_piFinset.mp ha i)).trans_le
      (WithBot.coe_le_coe.mpr (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hm) _)))

theorem linearBoxes_card {Q : F[X]} (hq : Q ≠ 0) (r : ι → ℕ) (n : ℕ) :
    ((linearBoxes Q r).B n).card = (Fintype.card F) ^ (∑ i, (r i*n-Q.natDegree)) := by
  simp only [linearBoxes,card_image_of_injective _ (scaleBy_injective hq),scaledBox,
    Fintype.card_piFinset,card_ball,prod_pow_eq_pow_sum]

def linearAvg (Q : F[X]) (r : ι → ℕ) (g : (ι → F[X]) → ℂ) (n : ℕ) (x : ι → F[X]) :=
  ((Fintype.card F:ℂ)⁻¹) ^ (∑ i, (r i*n-Q.natDegree)) *
  ∑ a ∈ scaledBox Q r n, g (x + scaleBy Q a)

theorem linearAvg_le {Q : F[X]} (hq : Q ≠ 0) (r : ι → ℕ) (g : (ι → F[X]) → ℂ)
    (n : ℕ) (x : ι → F[X]) :
    ‖linearAvg Q r g n x‖ₑ ≤ (linearBoxes Q r).avg (fun y => ‖g y‖ₑ) n x := by
  let s := (linearBoxes Q r).coset n x
  have hs : 0 < s.card := card_pos.mpr ⟨x,NestedBoxes.self_coset _ _ _⟩
  have h : ‖linearAvg Q r g n x‖ ≤ (∑ a ∈ s, ‖g a‖) / s.card := by
    have hcard : s.card = _ := ((linearBoxes Q r).card_coset n x).trans (linearBoxes_card hq r n)
    rw [hcard,linearAvg,norm_mul,norm_pow,norm_inv,Complex.norm_natCast,inv_pow,
      div_eq_inv_mul,Nat.cast_pow]
    have hs' : ∑ a ∈ s, ‖g a‖ = ∑ a ∈ scaledBox Q r n, ‖g (x + scaleBy Q a)‖ := by
      exact ((linearBoxes Q r).sum_coset n x (fun a => ‖g a‖)).trans
        (sum_image (f:=fun a => ‖g (x+a)‖) (scaleBy_injective hq).injOn)
    rw [hs']
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hh := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (by intros; positivity)] at hh
  simpa only [ofReal_norm,NestedBoxes.avg,s] using hh

theorem linear_maximal {Q : F[X]} (hq : Q ≠ 0) (r : ι → ℕ) (H : ℕ)
    (g : (ι → F[X]) → ℂ) :
    (∑' x, ⨆ n : ℕ, ⨆ _ : H ≤ n, ‖linearAvg Q r g n x‖ₑ^2) ≤ 16 * ∑' x, ‖g x‖ₑ^2 := by
  let := countable_poly F
  apply le_trans _ ((linearBoxes Q r).strong_two H (fun x => ‖g x‖ₑ))
  exact ENNReal.tsum_le_tsum fun x => iSup₂_le fun n hn =>
    ENNReal.pow_le_pow_left (le_iSup₂_of_le n hn (linearAvg_le hq r g n x))

end FunctionFieldBourgain
