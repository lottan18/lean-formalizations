import GroupIntersective.ProductGrid
import GroupIntersective.EvenMoment

/-! The tensorization step. The unprocessed coordinates A carry the
original sum. On B we have kept second moments, and on C we have kept
the high moments. The sums of squares in the old B coordinates are
exactly the vector norm in the one-coordinate estimate. -/
noncomputable section
open Finset Function
open scoped Classical
namespace GroupIntersective.GS

abbrev Family := Finset ℕ → Point → ℂ

structure Centered (F : Family) : Prop where
  localize : ∀ S x y, (∀ i ∈ S, x i = y i) → F S x = F S y
  center : ∀ S q, q ∈ S → ∀ x, ∑ r ∈ range q, F S (update x q r) = 0

def block (F : Family) (A C : Finset ℕ) (x : Point) := ∑ U ∈ A.powerset, F (U ∪ C) x

def frame (F : Family) (m : ℕ) (A B C : Finset ℕ) (x : Point) :=
  ∑ T ∈ B.powerset, (16*(m:ℝ))^T.card * avg B (fun y => ‖block F A (C ∪ T) (patch B x y)‖^2)

variable {A B C : Finset ℕ} {F : Family} {q m : ℕ}

theorem patch_update (hq : q ∉ B) (x y : Point) (r : ℕ) :
    patch B (update x q r) y = update (patch B x y) q r := by
  funext i
  by_cases hi : i=q <;> simp [hi,patch,hq]

theorem patch_insert (hq : q ∉ B) (x y : Point) (r : ℕ) :
    patch (insert q B) x (update y q r) = patch B (update x q r) y := by
  funext i
  by_cases hi : i=q <;> simp [hi,patch,hq]

theorem block_center (hc : Centered F) (A C : Finset ℕ) (q : ℕ) (x : Point) :
    ∑ r ∈ range q, block F A (insert q C) (update x q r) = 0 := by
  unfold block
  rw [sum_comm]
  exact sum_eq_zero fun U _ => hc.center _ q (by simp) x

theorem block_fixed (hc : Centered F) (hA : q ∉ A) (hC : q ∉ C) (x : Point) (r : ℕ) :
    block F A C (update x q r) = block F A C x := by
  refine sum_congr rfl fun U hu => hc.localize _ _ _ fun i hi => update_of_ne ?_ _ _
  rintro rfl
  exact (mem_union.mp hi).elim (fun h => hA (mem_powerset.mp hu h)) hC

theorem block_insert (hc : Centered F) (hA : q ∉ A) (hC : q ∉ C) (x : Point) (r : ℕ) :
    block F (insert q A) C (update x q r) =
      block F A C x + block F A (insert q C) (update x q r) := by
  conv_rhs => lhs; rw [←block_fixed hc hA hC x r]
  simp only [block,sum_powerset_insert hA,insert_union,union_insert]

theorem frame_insert (hc : Centered F) (hq : 0 < q) (hA : q ∉ A) (hB : q ∉ B)
    (hC : q ∉ C) (x : Point) :
    frame F m A (insert q B) C x =
      frame F m A B C x + 16*(m:ℝ) *
        ((∑ r ∈ range q, frame F m A B (insert q C) (update x q r)) / q) := by
  unfold frame
  rw [sum_powerset_insert hB]
  congr 1
  · refine sum_congr rfl fun T ht => ?_
    have hT : q ∉ T := fun htq => hB (mem_powerset.mp ht htq)
    rw [avg_insert hB]
    congr 1
    refine avg_congr fun y _ => ?_
    simp only [patch_insert hB,patch_update hB,block_fixed hc hA
      (show q ∉ C ∪ T by simp [hC,hT]),sum_const,card_range,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by positivity)
  · conv_rhs => rw [sum_comm, sum_div, mul_sum]
    refine sum_congr rfl fun T ht => ?_
    have hT : q ∉ T := fun htq => hB (mem_powerset.mp ht htq)
    rw [card_insert_of_notMem hT, pow_succ',avg_insert hB]
    simp only [patch_insert hB,insert_union,union_insert,avg]
    simp only [sum_div,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    refine sum_congr rfl fun r _ => ?_
    ring


private def wt (B : Finset ℕ) (m : ℕ) (p : Finset ℕ × Point) :=
  (16*(m:ℝ))^p.1.card / (modulus B:ℝ)

private def vec (F : Family) (A B C : Finset ℕ) (x : Point) (p : Finset ℕ × Point) :=
  block F A (C ∪ p.1) (patch B x p.2)

private theorem frame_norm (F : Family) (m : ℕ) (A B C : Finset ℕ) (x : Point) :
    frame F m A B C x =
      ∑ p ∈ B.powerset ×ˢ grid B, wt B m p * ‖vec F A B C x p‖^2 := by
  rw [frame,sum_product]
  refine sum_congr rfl fun T ht => ?_
  simp only [avg,wt,vec,←mul_sum]
  ring

theorem frame_step (hc : Centered F) (hm : 1 ≤ m) (hq : 0 < q) (hA : q ∉ A) (hB : q ∉ B)
    (hC : q ∉ C) (x : Point) :
    (∑ r ∈ range q, frame F m (insert q A) B C (update x q r)^m)/q ≤
      frame F m A (insert q B) C x ^ m +
      (16*(m:ℝ))^(2*m) * ((∑ r ∈ range q, frame F m A B (insert q C) (update x q r)^m)/q) := by
  rw [frame_insert hc hq hA hB hC]
  have hw (i) (_ : i ∈ B.powerset ×ˢ grid B) : 0 ≤ wt B m i := by unfold wt; positivity
  let a := vec F A B C x
  let b := fun r => vec F A B (insert q C) (update x q r)
  have hb (p) (_ : p ∈ B.powerset ×ˢ grid B) : ∑ r ∈ range q, b r p = 0 := by
    simp only [b,vec,insert_union,patch_update hB]
    exact block_center hc _ _ _ _
  have hv (r : ℕ) : frame F m (insert q A) B C (update x q r) =
      ∑ p ∈ B.powerset ×ˢ grid B, wt B m p * ‖a p+b r p‖^2 := by
    rw [frame_norm]
    refine sum_congr rfl fun p hp => ?_
    have hp' : q ∉ p.1 := fun hu => hB (mem_powerset.mp (mem_product.mp hp).1 hu)
    simp only [vec,a,b,insert_union,patch_update hB,
      block_insert hc hA (show q ∉ C ∪ p.1 by simp [hC,hp'])]
  simp only [hv,frame_norm F m A B]
  exact coordinate hw hm hq a b hb

def moment (F : Family) (m : ℕ) (A B C : Finset ℕ) :=
  avg (A ∪ C) (fun x => frame F m A B C x ^ m)

theorem moment_step (hc : Centered F) (hm : 1 ≤ m) (hq : 0 < q) (hA : q ∉ A) (hB : q ∉ B)
    (hC : q ∉ C) :
    moment F m (insert q A) B C ≤ moment F m A (insert q B) C +
      (16*(m:ℝ))^(2*m) * moment F m A B (insert q C) := by
  have h : q ∉ A ∪ C := by simp [hA,hC]
  simp only [moment,insert_union,union_insert,avg_insert h,←avg_mul,←avg_add]
  exact avg_mono fun x _ => frame_step hc hm hq hA hB hC x

end GroupIntersective.GS
