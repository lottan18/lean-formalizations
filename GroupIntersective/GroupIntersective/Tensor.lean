import GroupIntersective.CoordinateStep

/-! Iteration of the finite one-coordinate estimate. -/
noncomputable section
open Finset Function
open scoped Classical
namespace GroupIntersective.GS

variable {A B C Q : Finset ℕ} {F : Family} {m d : ℕ}

private theorem tensor (hc : Centered F) (hm : 1 ≤ m)
    (hp : ∀ q ∈ A, 0 < q) (hab : Disjoint A B) (hac : Disjoint A C) :
    moment F m A B C ≤ ∑ S ∈ A.powerset, ((16*(m:ℝ))^(2*m))^S.card *
      moment F m ∅ (B ∪ (A \ S)) (C ∪ S) := by
  induction A using Finset.induction_on generalizing B C with
  | empty => simp
  | @insert q A hq ih =>
    obtain ⟨hB,hAB⟩ := disjoint_insert_left.mp hab
    obtain ⟨hC,hAC⟩ := disjoint_insert_left.mp hac
    have hp' : ∀ p ∈ A, 0 < p := fun p h => hp _ (mem_insert_of_mem h)
    refine (moment_step hc hm (hp _ (mem_insert_self _ _)) hq hB hC).trans ?_
    rw [sum_powerset_insert hq]
    apply add_le_add
    · refine (ih hp' (disjoint_insert_right.mpr ⟨hq,hAB⟩) hAC).trans ?_
      apply le_of_eq
      refine sum_congr rfl fun S hs => ?_
      have hqs : q ∉ S := fun h => hq (mem_powerset.mp hs h)
      have hu : insert q B ∪ (A \ S) = B ∪ (insert q A \ S) := by
        ext i
        by_cases hi : i=q <;> simp [hi,hqs]
      rw [hu]
    · refine (mul_le_mul_of_nonneg_left (ih hp' hAB
        (disjoint_insert_right.mpr ⟨hq,hAC⟩)) (by positivity)).trans ?_
      rw [mul_sum]
      apply le_of_eq
      refine sum_congr rfl fun S hs => ?_
      have hqs : q ∉ S := fun h => hq (mem_powerset.mp hs h)
      have hu : insert q A \ insert q S = A \ S := by
        ext i
        by_cases hi : i=q <;> simp [hi,hq]
      rw [hu,card_insert_of_notMem hqs,pow_succ',mul_assoc,union_insert,insert_union]

def deriv (F : Family) (Q S : Finset ℕ) (x : Point) : ℝ :=
  ∑ T ∈ (Q \ S).powerset, avg T (fun y => ‖F (S ∪ T) (patch T x y)‖^2)

def mass (F : Family) (Q : Finset ℕ) :=
  ∑ S ∈ Q.powerset, avg S (fun x => ‖F S x‖^2)

def Homogeneous (F : Family) (d : ℕ) := ∀ S : Finset ℕ, S.card ≠ d → ∀ x, F S x = 0

theorem patch_trim (hc : Centered F) (hp : ∀ q ∈ B, 0 < q)
    (hBC : Disjoint B C) (x : Point) {T : Finset ℕ} (ht : T ⊆ B) :
    avg B (fun y => ‖F (C ∪ T) (patch B x y)‖^2) =
    avg T (fun y => ‖F (C ∪ T) (patch T x y)‖^2) := by
  have eq (y : Point) : F (C ∪ T) (patch B x y) = F (C ∪ T) (patch T x y) := by
    apply hc.localize
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · have hu := disjoint_right.mp hBC hi
      simp [patch,hu,show i ∉ T from fun h => hu (ht h)]
    · simp [patch,hi,ht hi]
  simp only [eq]
  refine avg_trim ht hp fun u v huv => ?_
  congr 3
  funext i
  by_cases hi : i ∈ T
  · simp [patch,hi,huv i hi]
  · simp [patch,hi]

theorem end_frame (hc : Centered F) (hd : Homogeneous F d)
    (hp : ∀ q ∈ Q, 0 < q) (S : Finset ℕ) (x : Point) :
    frame F m ∅ (Q \ S) S x = (16*(m:ℝ))^(d-S.card) * deriv F Q S x := by
  simp only [frame,block,powerset_empty,sum_singleton,empty_union,deriv,mul_sum]
  refine sum_congr rfl fun T ht => ?_
  have hT := mem_powerset.mp ht
  have hst : Disjoint S T := disjoint_sdiff.mono_right hT
  rw [patch_trim hc (fun q hq => hp q (mem_sdiff.mp hq).1) disjoint_sdiff.symm x hT]
  by_cases h : (S ∪ T).card = d
  · rw [card_union_of_disjoint hst] at h
    rw [show d-S.card = T.card by omega]
  · simp [hd _ h,avg]

theorem tensor_bound (hc : Centered F) (hd : Homogeneous F d)
    (hm : 1 ≤ m) (hp : ∀ q ∈ Q, 0 < q) :
    avg Q (fun x => ‖block F Q ∅ x‖^(2*m)) ≤
    ∑ S ∈ Q.powerset, ((16*(m:ℝ))^(2*m))^S.card *
      avg S (fun x => ((16*(m:ℝ))^(d-S.card) * deriv F Q S x)^m) := by
  have h := tensor hc hm hp (disjoint_empty_right (s := Q)) (disjoint_empty_right (s := Q))
  simpa only [moment,union_empty,empty_union,end_frame hc hd hp,
    show ∀ x, frame F m Q ∅ ∅ x = ‖block F Q ∅ x‖^2 by intro x; simp [frame],
    pow_mul] using h

end GroupIntersective.GS
