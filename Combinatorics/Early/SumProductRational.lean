import Early.SumProductMixed

/-! Inclusion-exclusion, Corollary 3.7 and the first two bounds of
Theorem 3.3 for positive starting points. We write the estimates
with denominators cleared. The parity bounds are used for k ≥ 8,
and hold for k ≥ 3. At k = 2 the printed even formula would give
four sums for a two-element set, which only has three. -/
open Finset
open scoped Pointwise
namespace Early.SumProduct

section Union
variable {G : Type*} [AddCommMonoid G] [DecidableEq G]

theorem equation_2 (B C : Finset G) :
    (B+B).card + (C+C).card + (B+C).card ≤
      ((B∪C)+(B∪C)).card + ((B+B)∩(C+C)).card + ((B+B)∩(B+C)).card + ((C+C)∩(B+C)).card := by
  let U := B+B
  let V := C+C
  let W := B+C
  have hs : U ∪ V ∪ W ⊆ (B∪C)+(B∪C) := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hx|hx
      · obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp hx
        exact mem_add.mpr ⟨a,mem_union_left _ ha,b,mem_union_left _ hb,he⟩
      · obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp hx
        exact mem_add.mpr ⟨a,mem_union_right _ ha,b,mem_union_right _ hb,he⟩
    · obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp hx
      exact mem_add.mpr ⟨a,mem_union_left _ ha,b,mem_union_right _ hb,he⟩
  have ht := card_union_add_card_inter U V
  have hu := card_union_add_card_inter (U ∪ V) W
  rw [union_inter_distrib_right] at hu
  have hv := card_union_le (U ∩ W) (V ∩ W)
  have := card_le_card hs
  change U.card + V.card + W.card ≤
    ((B∪C)+(B∪C)).card + (U∩V).card + (U∩W).card + (V∩W).card
  omega

end Union

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r : ℚ} {x y R : K} {m n k : ℕ}

omit [IsStrictOrderedRing K] in
theorem Separate.disjoint (hs : Separate x y R) (m n : ℕ) :
    Disjoint (geometric x R m) (geometric y R n) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,he⟩ := mem_image.mp hb
  exact hs i j he.symm

theorem equation_9 (hr : 1 < r) (hx : 0 < x) (m : ℕ) :
    let B := geometric x (r:K) m
    2 * (B+B).card = m^2+m := by
  intro B
  have h := (lemma_2_4_positive hr hx.ne' (Subset.refl B)).count
  rw [show B.card=m from gp_card hx (cast_ratio hr) m] at h
  exact h

def loss (m n : ℕ) := min (m-2) (n-1) + 2*min (m-1) n + (n-1)

theorem corollary_3_7_positive (hr : 1 < r) (hn : r ≠ 2) (hx : 0 < x) (hy : 0 < y)
    (hm : n ≤ m) (hd : Disjoint (geometric x (r:K) m) (geometric y (r:K) n)) :
    let A := geometric x (r:K) m ∪ geometric y (r:K) n
    (m+n)^2 + (m+n) ≤ 2*((A+A).card + loss m n) := by
  intro A
  by_cases hs : Separate x y (r:K)
  · let B := geometric x (r:K) m
    let C := geometric y (r:K) n
    have hu := equation_2 B C
    have h₁ : 2 * (B+B).card = m^2+m := equation_9 hr hx m
    have h₂ : 2 * (C+C).card = n^2+n := equation_9 hr hy n
    have h₃ : ((B+B)∩(C+C)).card ≤ min (m-1) n := equation_10 hr hn hx.ne' hs hm
    have h₄ : ((B+B)∩(B+C)).card ≤ min (m-1) n := equation_11 hr hn hx.ne' hs m n
    have h₅ : ((C+C)∩(C+B)).card ≤ min (n-1) m := equation_11 hr hn hy.ne' hs.symm n m
    rw [add_comm C B] at h₅
    have h₆ : m*n ≤ (B+C).card + min (m-2) (n-1) := equation_12 hr hn hx hy hs hm
    change (m+n)^2 + (m+n) ≤ 2*(((B∪C)+(B∪C)).card + loss m n)
    unfold loss
    have h₇ := Nat.min_le_left (n-1) m
    linarith
  · have hk : A.card=m+n := by
      unfold A
      rw [card_union_of_disjoint hd,gp_card hx (cast_ratio hr),gp_card hy (cast_ratio hr)]
    have hu : 2*(A+A).card = A.card^2 + A.card := (same_orbit hr hx.ne' hs m n).count
    rw [hk] at hu
    omega


private theorem loss_bound (hm : n ≤ m) (hk : 3 ≤ m+n) :
    2*loss m n + (if (m+n)%2=0 then 10 else 8) ≤ 4*(m+n) := by
  unfold loss
  split <;> omega

theorem rational_ordered (hr : 1 < r) (hn : r ≠ 2) (hx : 0 < x) (hy : 0 < y)
    (hm : n ≤ m) (hk : 3 ≤ k)
    (he : (geometric x (r:K) m ∪ geometric y (r:K) n).card = k) :
    let A := geometric x (r:K) m ∪ geometric y (r:K) n
    k^2 + (if k%2=0 then 10 else 8) ≤ 2*(A+A).card + 3*k := by
  intro A
  by_cases hs : Separate x y (r:K)
  · have hd := hs.disjoint m n
    have hc : m+n=k := by
      rwa [card_union_of_disjoint hd,gp_card hx (cast_ratio hr),gp_card hy (cast_ratio hr)] at he
    rw [←hc] at hk ⊢
    have ht : (m+n)^2 + (m+n) ≤ 2*((A+A).card + loss m n) :=
      corollary_3_7_positive hr hn hx hy hm hd
    have := loss_bound hm hk
    omega
  · have ht : 2*(A+A).card = k^2 + k := by
      rw [←he]; exact (same_orbit hr hx.ne' hs m n).count
    split <;> omega

theorem theorem_3_3_rational (hr : 1 < r) (hn : r ≠ 2) (hx : 0 < x) (hy : 0 < y)
    (hk : 3 ≤ k) (he : (geometric x (r:K) m ∪ geometric y (r:K) n).card = k) :
    let A := geometric x (r:K) m ∪ geometric y (r:K) n
    k^2 + (if k%2=0 then 10 else 8) ≤ 2*(A+A).card + 3*k := by
  rcases le_total n m with hm|hm
  · exact rational_ordered hr hn hx hy hm hk he
  · rw [union_comm] at he ⊢
    exact rational_ordered hr hn hy hx hm hk he

end Early.SumProduct
