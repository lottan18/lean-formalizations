module
public import LottPackedCore
public import Papers.arxiv_2508_03650.Defs

public section
/-!
# Upper bounds for the square-difference table on intervals of length at most 300

Translate the minimum to zero, branch on one candidate at a time, and bound
the number of selected vertices at a leaf by a clique cover in the forbidden
difference graph. Each 14-bit slot contains a 5-bit shape number and a
9-bit translation. We check the 28 shapes and the mask of allowed differences
in the kernel. There are no disjointness or minimality requirements on a cover.

This uses the definitions and the zero-neighborhood reduction of the Google
DeepMind formalization of Dean–Havard–Hawkins–Heard–Lott–Rice, arXiv:2508.03650.
-/

open Papers.arxiv_2508_03650 Finset

namespace Lott.Packed

private def triples : List (Nat × Nat × Nat) :=
  [(0, 0, 0), (1, 0, 1), (2, 0, 2), (3, 0, 3),
   (4, 0, 4), (5, 0, 5), (6, 0, 6), (7, 0, 7),
   (8, 0, 8), (9, 0, 9), (10, 0, 10), (11, 0, 11),
   (12, 0, 12), (13, 0, 13), (14, 0, 14), (15, 0, 15),
   (16, 0, 16), (17, 0, 17), (3, 4, 5), (4, 3, 5),
   (5, 12, 13), (6, 8, 10), (8, 6, 10), (8, 15, 17),
   (9, 12, 15), (12, 5, 13), (12, 9, 15), (15, 8, 17),
   (0,1,0), (0,1,0), (0,1,0), (0,1,0)]

private def stamp (t : Nat × Nat × Nat) : Nat :=
  if t.1^2 + t.2.1^2 = t.2.2^2 then 2^0 ||| 2^(t.1^2) ||| 2^(t.2.2^2) else 0

private theorem check_shapes : ∀ i : Fin 32,
    shape i.val = stamp (triples[i.val]?.getD (0,1,0)) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem check_open : ∀ i : Fin 601, openAt.testBit i.val = false →
    ∃ j : Fin 18, i.val = 300 + j.val^2 ∨ i.val + j.val^2 = 300 := by decide +kernel

@[expose] def Bound (a k : Nat) : Prop :=
  ∀ A : Finset Nat, IsDiffFreeFinset posSquareSet A →
    (∀ x ∈ A, x < 300 ∧ a.testBit x = true) → A.card ≤ k

private theorem Bound.merge {a b i j : Nat} (ha : Bound a i) (hb : Bound b j) :
    Bound (Nat.lor a b) (i+j) := by
  intro A hA h
  let p (x : Nat) := a.testBit x = true
  rw [← card_filter_add_card_filter_not (s := A) p]
  apply Nat.add_le_add
  · apply ha _ (hA.subset (filter_subset _ _))
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    exact ⟨(h x hx).1,hp⟩
  · apply hb _ (hA.subset (filter_subset _ _))
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨hl,ht⟩ := h x hx
    change (a ||| b).testBit x = true at ht
    rw [Nat.testBit_or,Bool.or_eq_true] at ht
    exact ⟨hl,ht.resolve_left hp⟩

private theorem no_square {A : Finset Nat} (hA : IsDiffFreeFinset posSquareSet A)
    {x y : Nat} (hx : x ∈ A) (hy : y ∈ A) (j : Nat) (he : x = y + j^2) : x = y := by
  by_contra hn
  apply (isDiffFreeFinset_def _ _).mp hA x hx y hy hn
  refine (mem_posSquareSet_iff _).mpr ⟨j,?_,?_⟩
  · by_contra! hj
    simp [Nat.eq_zero_of_le_zero hj] at he
    contradiction
  · rw [he]
    push_cast
    ring

private theorem stamp_bound (u v w b : Nat) :
    Bound (Nat.shiftLeft (stamp (u,v,w)) b) 1 := by
  intro A hA h
  have hit (x : Nat) (hx : x ∈ A) :
      u^2 + v^2 = w^2 ∧ (x = b ∨ x = b + u^2 ∨ x = b + w^2) := by
    have ht := (h x hx).2
    change (stamp (u,v,w) <<< b).testBit x = true at ht
    simp only [stamp,Nat.testBit_shiftLeft] at ht
    split at ht
    · simp only [Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true,
        Nat.testBit_two_pow,decide_eq_true_eq] at ht
      omega
    · simp at ht
  apply card_le_one.mpr
  intro x hx y hy
  have ⟨he,hx'⟩ := hit x hx
  have hy' := (hit y hy).2
  rcases hx' with e|e|e <;> rcases hy' with f|f|f
  · omega
  · exact (no_square hA hy hx u (by omega)).symm
  · exact (no_square hA hy hx w (by omega)).symm
  · exact no_square hA hx hy u (by omega)
  · omega
  · exact (no_square hA hy hx v (by omega)).symm
  · exact no_square hA hx hy w (by omega)
  · exact no_square hA hx hy v (by omega)
  · omega

private theorem slot_bound (c : Nat) : Bound (slot c) 1 := by
  unfold slot
  rw [check_shapes ⟨c%32,Nat.mod_lt _ (by decide)⟩]
  exact stamp_bound _ _ _ _

private theorem run_bound (k c : Nat) : Bound (run k c) k := by
  induction k generalizing c with
  | zero =>
    intro A _ h
    have he : A = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have := (h x hx).2
      simp [run] at this
    simp [he]
  | succ k ih =>
    rw [run,Nat.add_comm k 1]
    exact (slot_bound _).merge (ih _)

private theorem block_bound (c : Nat) : Bound (block c) 8 :=
  (Bound.merge (Bound.merge (slot_bound _) (slot_bound _))
    (Bound.merge (slot_bound _) (slot_bound _))).merge
    (Bound.merge (Bound.merge (slot_bound _) (slot_bound _))
      (Bound.merge (slot_bound _) (slot_bound _)))

private theorem blocks_bound (r k c : Nat) : Bound (blocks r k c) (r+8*k) := by
  induction k generalizing c with
  | zero => simpa [blocks] using run_bound r c
  | succ k ih =>
    rw [blocks,show r + 8*(k+1) = 8 + (r+8*k) by omega]
    exact (block_bound _).merge (ih _)

private theorem cover_bound (k c : Nat) : Bound (cover k c) k := by
  simpa only [cover,Nat.mod_add_div] using blocks_bound (k%8) (k/8) c

private theorem keep {A : Finset Nat} (hA : IsDiffFreeFinset posSquareSet A)
    {x v : Nat} (hx : x ∈ A) (hv : v ∈ A) (hne : x ≠ v)
    (hx' : x < 300) (hv' : v ≤ 300) : openAt.testBit (300-v+x) = true := by
  by_contra hn
  have hf : openAt.testBit (300-v+x) = false := Bool.eq_false_iff.mpr hn
  obtain ⟨j,hj⟩ := check_open ⟨300-v+x,by omega⟩ hf
  apply hne
  dsimp only at hj
  rcases hj with h|h
  · exact no_square hA hx hv j.val (by omega)
  · exact (no_square hA hv hx j.val (by omega)).symm

private theorem sound {a k : Nat} {t : Tree} (h : verify a k t = true) :
    Bound a k := by
  induction t generalizing a k with
  | leaf w =>
    intro A hA ha
    rw [verify,Nat.beq_eq] at h
    apply cover_bound k w A hA
    intro x hx
    obtain ⟨hl,ht⟩ := ha x hx
    change (cover k w &&& a) = a at h
    rw [← h,Nat.testBit_and,Bool.and_eq_true] at ht
    exact ⟨hl,ht.1⟩
  | node v l r il ir =>
    simp only [verify,Bool.and_eq_true,Nat.ble_eq] at h
    obtain ⟨⟨hk,hv⟩,hi,he⟩ := h
    intro A hA ha
    by_cases hm : v ∈ A
    · have hsub := erase_subset v A
      have hb : (A.erase v).card ≤ k-1 := by
        apply il hi _ (hA.subset hsub)
        intro x hx
        obtain ⟨hl,ht⟩ := ha x (hsub hx)
        refine ⟨hl,?_⟩
        change (a &&& (openAt >>> (300-v))).testBit x = true
        rw [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true]
        exact ⟨ht,keep hA (hsub hx) hm (ne_of_mem_erase hx) hl hv⟩
      rw [← card_erase_add_one hm]
      omega
    · apply ir he A hA
      intro x hx
      obtain ⟨hl,ht⟩ := ha x hx
      have hn : v ≠ x := fun e => hm (e ▸ hx)
      refine ⟨hl,?_⟩
      change (a &&& (full ^^^ (1 <<< v))).testBit x = true
      rw [Nat.testBit_and,Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,
        show full = 2^300-1 by decide +kernel,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow]
      simp [ht,hl,hn]

/-- Translate the minimum to zero, then drop that vertex. Every remaining
vertex belongs to the root mask since its distance from the minimum is
positive and is not a square. -/
theorem upper {N k a : Nat} (hN : N ≤ 300) (ha : root N = a) (h : Valid a k) :
    forbidDiffMax posSquareSet N ≤ k+1 := by
  subst a
  obtain ⟨t,ht⟩ := h
  rw [forbidDiffMax_le_iff]
  intro A hsub hf
  by_cases hA : A.Nonempty
  · let m := A.min' hA
    have hm : m ∈ A := min'_mem A hA
    have hp : 1 ≤ m := (mem_Icc.mp (hsub hm)).1
    have hl : ∀ x ∈ A, m ≤ x := fun x hx => min'_le A x hx
    let B := A.image (· - m)
    have hB : IsDiffFreeFinset posSquareSet B := hf.shift_sub m hl
    have hz : 0 ∈ B := mem_image.mpr ⟨m,hm,Nat.sub_self _⟩
    have he : B.card = A.card := by
      apply card_image_of_injOn
      intro x hx y hy he
      have := hl x hx
      have := hl y hy
      dsimp only at he
      omega
    rw [← he,← card_erase_add_one hz]
    refine Nat.add_le_add_right (sound ht _ (hB.subset (erase_subset 0 B)) ?_) 1
    intro x hx
    obtain ⟨hn,hx⟩ := mem_erase.mp hx
    have hx' : x < N := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have hu := (mem_Icc.mp (hsub hy)).2
      omega
    have hlt := hx'.trans_le hN
    refine ⟨hlt,?_⟩
    change ((1 <<< N) - 1 &&& (openAt >>> (300-0))).testBit x = true
    rw [Nat.testBit_and,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hx',keep hB hx hz hn hlt (by decide)⟩
  · simp [not_nonempty_iff_eq_empty.mp hA]

/-! # Interval cuts in the square-difference search

In a split we retain the selected points. A cut uses an earlier bound on
an interval, together with a clique cover of the remaining candidates. -/

theorem Bound.weaken {a b i j : Nat} (h : Bound b i)
    (sub : Nat.land b a = a) (hij : i ≤ j) : Bound a j := by
  intro A hA ha
  refine (h A hA ?_).trans hij
  intro x hx
  obtain ⟨hl,ht⟩ := ha x hx
  change b &&& a = a at sub
  rw [← sub,Nat.testBit_and,Bool.and_eq_true] at ht
  exact ⟨hl, ht.1⟩

theorem interval {m d : Nat} (u : Nat) (h : forbidDiffMax posSquareSet m ≤ d) :
    Bound ((2^m - 1) <<< u) d := by
  intro A hA ha
  have hr (x : Nat) (hx : x ∈ A) : u ≤ x ∧ x < u + m := by
    have ht := (ha x hx).2
    rw [Nat.testBit_shiftLeft] at ht
    simp only [Bool.and_eq_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at ht
    omega
  let B := A.image (· - u)
  have hB : IsDiffFreeFinset posSquareSet B := hA.shift_sub u (fun x hx => (hr x hx).1)
  have hc : B.card = A.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    have := hr x hx
    have := hr y hy
    dsimp only at he
    omega
  rw [← hc, ← card_image_of_injective B (f := fun x => x + 1)
    (show Function.Injective (fun x : Nat => x + 1) by intro x y hxy; exact Nat.add_right_cancel hxy)]
  refine (card_le_forbidDiffMax ?_ (hB.shift_add 1)).trans h
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  have := hr z hz
  exact mem_Icc.mpr (by omega)

theorem cut {a k m d u w : Nat} (h : forbidDiffMax posSquareSet m ≤ d)
    (hd : d ≤ k)
    (ht : Nat.land (Nat.lor ((2^m - 1) <<< u) (cover (k-d) w)) a = a) :
    Bound a k :=
  ((interval u h).merge (cover_bound (k-d) w)).weaken ht (by omega)

theorem closed {a k b j w : Nat} (h : Valid b j)
    (hj : j ≤ k) (ht : Nat.land (Nat.lor b (cover (k-j) w)) a = a) :
    Bound a k := by
  obtain ⟨t,ht'⟩ := h
  exact ((sound ht').merge (cover_bound (k-j) w)).weaken ht (by omega)

theorem branch {a k v l r : Nat} (hv : v ≤ 300)
    (hl : Nat.lor (incl a v) (1 <<< v) = l) (hr : excl a v = r)
    (left : Bound l k) (right : Bound r k) : Bound a k := by
  subst l r
  intro A hA ha
  by_cases hm : v ∈ A
  · apply left A hA
    intro x hx
    obtain ⟨hlt,ht⟩ := ha x hx
    refine ⟨hlt,?_⟩
    change ((a &&& (openAt >>> (300-v))) ||| (1 <<< v)).testBit x = true
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Nat.testBit_shiftRight,
        Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
    by_cases he : x = v
    · right; simp [he]
    · left; rw [Bool.and_eq_true]; exact ⟨ht,keep hA hx hm he hlt hv⟩
  · apply right A hA
    intro x hx
    obtain ⟨hlt,ht⟩ := ha x hx
    refine ⟨hlt,?_⟩
    have hn : v ≠ x := fun e => hm (e ▸ hx)
    change (a &&& (full ^^^ (1 <<< v))).testBit x = true
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,
      show full = 2^300-1 by decide +kernel,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow]
    simp [ht,hlt,hn]


theorem normalized {N k a : Nat} (hN : N ≤ 300)
    (ha : Nat.lor (root N) 1 = a) (h : Bound a k) :
    forbidDiffMax posSquareSet N ≤ k := by
  subst a
  rw [forbidDiffMax_le_iff]
  intro A hsub hf
  by_cases hA : A.Nonempty
  · let m := A.min' hA
    have hm : m ∈ A := min'_mem A hA
    have hp : 1 ≤ m := (mem_Icc.mp (hsub hm)).1
    have hl : ∀ x ∈ A, m ≤ x := fun x hx => min'_le A x hx
    let B := A.image (· - m)
    have hB : IsDiffFreeFinset posSquareSet B := hf.shift_sub m hl
    have hz : 0 ∈ B := mem_image.mpr ⟨m,hm,Nat.sub_self _⟩
    have he : B.card = A.card := by
      apply card_image_of_injOn
      intro x hx y hy he
      have := hl x hx
      have := hl y hy
      dsimp only at he
      omega
    rw [← he]
    apply h B hB
    intro x hx
    have hx' : x < N := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have hu := (mem_Icc.mp (hsub hy)).2
      have := hl y hy
      omega
    have hlt := hx'.trans_le hN
    refine ⟨hlt,?_⟩
    change (root N ||| 1).testBit x = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases hn : x = 0
    · right; simp [hn]
    left
    change ((1 <<< N) - 1 &&& (openAt >>> (300-0))).testBit x = true
    rw [Nat.testBit_and,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hx',keep hB hx hz hn hlt (by decide)⟩
  · simp [not_nonempty_iff_eq_empty.mp hA]


end Lott.Packed
