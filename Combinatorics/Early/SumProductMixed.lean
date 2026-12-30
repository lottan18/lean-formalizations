import Early.SumProductIntersections

/-! Equation (12), positive starting points. Within each fiber of
the mixed sum map keep the pair with least first index. The discarded
pairs come from a single geometric family by Lemma 3.5(iii). The two
index gaps are positive and unequal, so at least one is ≥ 2. -/
open Finset
open scoped Pointwise
namespace Early.SumProduct

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r : ℚ} {x y R : K} {m n : ℕ}

def rect (m n : ℕ) := range m ×ˢ range n

def mixed (x y R : K) (p : ℕ × ℕ) := x*R^p.1 + y*R^p.2

def later (x y R : K) (m n : ℕ) :=
  (rect m n).filter (fun p => ∃ q ∈ rect m n, q.1 < p.1 ∧ mixed x y R p = mixed x y R q)

theorem later_le (hr : 1 < r) (hn : r ≠ 2) (hx : 0 < x) (hy : 0 < y)
    (hs : Separate x y (r:K)) (hm : n ≤ m) :
    (later x y (r:K) m n).card ≤ min (m-2) (n-1) := by
  let T := later x y (r:K) m n
  have hc := cast_ratio (K := K) hr
  choose! q hq hlt he using fun p (hp : p ∈ T) => (mem_filter.mp hp).2
  have hs' (p) (hp : p ∈ T) : p.2 < (q p).2 := by
    by_contra! hn'
    have h₁ : x*(r:K)^(q p).1 < x*(r:K)^p.1 := gp_strict hx hc (hlt p hp)
    have h₂ : y*(r:K)^(q p).2 ≤ y*(r:K)^p.2 := (gp_strict hy hc).monotone hn'
    have hh := he p hp
    unfold mixed at hh
    linarith
  apply family_bound (T := T) (fun p => (q p).1) Prod.fst Prod.snd (fun p => (q p).2)
  · intro p hp t ht
    exact minus_family hr hn hx.ne' hs (hlt p hp) (hs' p hp) (hlt t ht)
      (hs' t ht) (he p hp) (he t ht)
  · intro p _ t _ _ h₁ h₂ _
    exact Prod.ext h₁ h₂
  · intro p hp
    have h₁ := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).1
    have h₂ := mem_range.mp (mem_product.mp (hq p hp)).2
    have h₃ := hlt p hp
    have h₄ := hs' p hp
    have hh := he p hp
    unfold mixed at hh
    have hg := minus_gap hc hs h₃ hh
    unfold low
    omega

theorem keep_le (hr : 1 < R) (hy : 0 < y) (x : K) (m n : ℕ) :
    (rect m n \ later x y R m n).card ≤ (geometric x R m + geometric y R n).card := by
  apply card_le_card_of_injOn (mixed x y R)
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_sdiff.mp hp).1
    exact mem_add.mpr ⟨_,mem_image_of_mem _ h₁,_,mem_image_of_mem _ h₂,rfl⟩
  · intro p hp q hq he
    obtain ⟨hpm,hp'⟩ := mem_sdiff.mp hp
    obtain ⟨hqm,hq'⟩ := mem_sdiff.mp hq
    rcases lt_trichotomy p.1 q.1 with h|h|h
    · exact (hq' (mem_filter.mpr ⟨hqm,p,hpm,h,he.symm⟩)).elim
    · unfold mixed at he
      rw [h] at he
      exact Prod.ext h ((gp_strict hy hr).injective (add_left_cancel he))
    · exact (hp' (mem_filter.mpr ⟨hpm,q,hqm,h,he⟩)).elim

theorem equation_12 (hr : 1 < r) (hn : r ≠ 2) (hx : 0 < x) (hy : 0 < y)
    (hs : Separate x y (r:K)) (hm : n ≤ m) :
    m*n ≤ (geometric x (r:K) m + geometric y (r:K) n).card + min (m-2) (n-1) := by
  have he : (rect m n \ later x y (r:K) m n).card + (later x y (r:K) m n).card = m*n := by
    unfold later
    rw [card_sdiff_add_card_eq_card (filter_subset _ _),rect,card_product,card_range,card_range]
  exact he.ge.trans (Nat.add_le_add (keep_le (cast_ratio hr) hy x m n)
    (later_le hr hn hx hy hs hm))

end Early.SumProduct
