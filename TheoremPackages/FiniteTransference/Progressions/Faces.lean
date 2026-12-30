import Progressions.Earlier.BoxDuals
import Mathlib.Logic.Equiv.Prod

/-! Lemma 4.1. Separate the samples in one coordinate, conditioning on
the other directions and the common translation. -/
open Finset PrimeLattice.IndependentBases
noncomputable section
namespace Progressions.GCS
variable {I J G X Y : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype G] [AddCommGroup G] [Fintype X] [Fintype Y]

theorem av_prod (f : X × Y → ℝ) :
    average f = average (fun x => average (fun y => f (x,y))) := by
  simp only [average,Fintype.card_prod,Fintype.sum_prod_type,Nat.cast_mul,← sum_div]
  ring

theorem av_mul (f : X → ℝ) (g : Y → ℝ) :
    average (fun p : X × Y => f p.1 * g p.2) = average f * average g := by
  simp only [average,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,
    ← mul_sum,← sum_mul]
  ring

theorem av_cs (f g : X → ℝ) :
    average (fun x => f x * g x) ^ 2 ≤ average (fun x => f x ^ 2) *
      average (fun x => g x ^ 2) := by
  unfold average
  rw [div_pow,div_mul_div_comm,← sq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => sq_nonneg _
  · exact fun _ _ => sq_nonneg _
  · intro i _
    rw [mul_pow]

abbrev Rest (i : I) (α : Type*) := {j : I // j ≠ i} → α
abbrev Bits (I : Type*) := I → Bool
abbrev Samples (I J : Type*) := I → Bool → J

def splice (i : I) {α : Type*} (y : α) (t : Rest i α) : I → α :=
  (Equiv.funSplitAt i α).symm (y,t)

omit [Fintype I] in
theorem at_splice (i : I) {α : Type*} (y : α) (t : Rest i α) :
    splice i y t i = y :=
  congrArg Prod.fst ((Equiv.funSplitAt i α).apply_symm_apply (y,t))

omit [Fintype I] in
theorem off_splice (i : I) {α : Type*} (y : α) (t : Rest i α) (j : I) (h : j ≠ i) :
    splice i y t j = t ⟨j,h⟩ :=
  congrFun (congrArg Prod.snd ((Equiv.funSplitAt i α).apply_symm_apply (y,t))) ⟨j,h⟩

def val (t : Samples I J) (v : Bits I) : I → J := fun j => t j (v j)

def cube (D : (I → J) → G) (F : Bits I → G → ℝ) :=
  average (fun t : Samples I J => average (fun x => ∏ v, F v (x + D (val t v))))

def side (i : I) (D : (I → J) → G) (F : Bits I → G → ℝ)
    (p : Rest i (Bool → J) × G) (b : Bool) (y : J) :=
  ∏ w : Rest i Bool, F (splice i b w) (p.2 + D (splice i y (fun j => p.1 j (w j))))

def overwrite (i : I) (b : Bool) (F : Bits I → G → ℝ) :=
  fun v : Bits I => F (Function.update v i b)

omit [Fintype J] [Fintype G] in
theorem side_overwrite (i : I) (D : (I → J) → G) (F : Bits I → G → ℝ)
    (p : Rest i (Bool → J) × G) (b u : Bool) :
    side i D (overwrite i b F) p u = side i D F p b := by
  have h (w : Rest i Bool) : Function.update (splice i u w) i b = splice i b w := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self,at_splice]
    · rw [Function.update_of_ne hj,off_splice _ _ _ _ hj,off_splice _ _ _ _ hj]
  funext y
  simp only [side,overwrite,h]

omit [Fintype J] [Fintype G] in
theorem split_vertices (i : I) (D : (I → J) → G) (F : Bits I → G → ℝ)
    (p : Rest i (Bool → J) × G) (y : Bool → J) :
    (∏ v, F v (p.2 + D (val (splice i y p.1) v))) =
      side i D F p false (y false) * side i D F p true (y true) := by
  have he (b : Bool) (w : Rest i Bool) :
      val (splice i y p.1) (splice i b w) = splice i (y b) (fun j => p.1 j (w j)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [val,at_splice]
    · simp only [val,off_splice _ _ _ _ hj]
  rw [← Equiv.prod_comp (Equiv.funSplitAt i Bool).symm
    (fun v => F v (p.2 + D (val (splice i y p.1) v))),Fintype.prod_prod_type,
    Fintype.prod_bool,mul_comm]
  change (∏ w, F (splice i false w) (_ + D (val _ (splice i false w)))) *
    (∏ w, F (splice i true w) (_ + D (val _ (splice i true w)))) = _
  simp only [he,side]

end Progressions.GCS
