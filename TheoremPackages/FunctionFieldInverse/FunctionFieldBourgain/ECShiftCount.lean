import FunctionFieldBourgain.ECFirst

/-! # Completing a prescribed pair of head tuples
For fixed heads the tail equations have a prescribed difference.
Their solution count is at most the count for difference zero. -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Polynomial Finset LLWProof
open scoped Classical

variable {T V : Type*} [DecidableEq V]

theorem pair_count (A : Finset T) (B : Finset V) (f g : T → V)
    (hf : ∀ t ∈ A, f t ∈ B) (_hg : ∀ t ∈ A, g t ∈ B) :
    (∑ x ∈ A, ∑ y ∈ A, if g y = f x then (1:ℝ) else 0) =
      ∑ z ∈ B, ((A.filter (fun t => f t = z)).card:ℝ) *
        ((A.filter (fun t => g t = z)).card:ℝ) := by
  rw [← sum_fiberwise_of_maps_to hf]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_card_nsmul (b:=((A.filter (fun t => g t = z)).card:ℝ)),nsmul_eq_mul]
  intro x hx
  rw [(mem_filter.mp hx).2,sum_boole]

theorem pair_le (A : Finset T) (f : T → V) (g : V → V) (hg : Function.Injective g) :
    (∑ x ∈ A, ∑ y ∈ A, if g (f y) = f x then (1:ℝ) else 0) ≤
      (∑ x ∈ A, ∑ y ∈ A, if f y = f x then (1:ℝ) else 0) := by
  let B := A.image f ∪ A.image (g ∘ f)
  have hf (t) (ht : t ∈ A) : f t ∈ B := mem_union_left _ (mem_image_of_mem _ ht)
  have hg' (t) (ht : t ∈ A) : (g ∘ f) t ∈ B := mem_union_right _ (mem_image_of_mem _ ht)
  have hd := pair_count A B (g ∘ f) (g ∘ f) hg' hg'
  simp only [Function.comp_apply,hg.eq_iff] at hd
  rw [pair_count A B f f hf hf] at hd
  have hs := pair_count A B f (g ∘ f) hf hg'
  simp only [Function.comp_apply] at hs
  rw [hs,pair_count A B f f hf hf]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  conv_rhs => rw [two_mul]; arg 2; rw [hd]
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  nlinarith [sq_nonneg (((A.filter (fun t => f t = z)).card:ℝ) -
    ((A.filter (fun t => g (f t) = z)).card:ℝ))]

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {s n p : ℕ} {r : ι → ℕ}

def tail (p : ℕ) (r : ι → ℕ) (w : Fin s → F[X]) (i : ↥(shadow p r)) :=
  powerSum i.val w

theorem tail_bound (s n : ℕ) (z : ↥(shadow p r) → F[X]) :
    (∑ x ∈ tuples F s n, ∑ y ∈ tuples F s n,
      if z + tail p r y = tail p r x then (1:ℝ) else 0) ≤ J F p r s n := by
  refine (pair_le (tuples F s n) (tail p r) (z + ·) (add_right_injective z)).trans_eq ?_
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  have he : tail p r v = tail p r u ↔ ∀ j ∈ shadow p r, powerSum j v = powerSum j u :=
    ⟨fun h j hj => congrFun h ⟨j,hj⟩,fun h => funext fun i => h i i.2⟩
  simp only [he]

end FunctionFieldBourgain.EC
