import Early.SumProductSignedZero

/-! Equation (12) for general signed ratios. In the nonzero case
a pair of repeated representations has unequal index gaps even
after taking absolute values. -/
open Finset
open scoped Pointwise
namespace Early.SumProduct

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r : ℚ} {x y R z : K} {m n : ℕ}

theorem later_nonzero (hr : Regular r) (hx : x ≠ 0)
    (hs : y ∉ orbit x (r:K)) (hm : n≤m)
    (hz : 0 ∉ geometric x (r:K) m + geometric y (r:K) n) :
    (later x y (r:K) m n).card ≤ min (m-2) (n-1) := by
  let T := later x y (r:K) m n
  let R : K := r
  have ht := signed_cast (K:=K) hr.1
  have h₀ := signed_ne ht
  choose! q hq hlt he using fun p (hp : p ∈ T) => (mem_filter.mp hp).2
  have ha (p) (hp : p ∈ T) : ((q p).1:ℤ) < (p.1:ℤ) := by exact_mod_cast hlt p hp
  have hb (p) (hp : p ∈ T) :
      x*R^(p.1:ℤ)+y*R^(p.2:ℤ)=x*R^((q p).1:ℤ)+y*R^((q p).2:ℤ) := by
    simpa [mixed,R] using he p hp
  have hc (p) (hp : p ∈ T) : x*R^(p.1:ℤ)+y*R^(p.2:ℤ) ≠ 0 := by
    intro hh
    rw [zpow_natCast,zpow_natCast] at hh
    apply hz
    rw [←hh]
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
    exact add_mem_add (mem_image_of_mem _ h₁) (mem_image_of_mem _ h₂)
  apply family_bound (T:=T) (fun p => (q p).1) Prod.fst Prod.snd (fun p => (q p).2)
  · intro p hp t ht'
    exact (parallel_iii hr.1 (ne_neg_two hr.2.1) hx hs (ha p hp) (ha t ht')
      (hb p hp) (hb t ht') (hc p hp)).shift
  · intro p _ t _ _ h₁ h₂ _
    exact Prod.ext h₁ h₂
  · intro p hp
    have h₁ := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).1
    have h₂ := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).2
    have h₃ := mem_range.mp (mem_product.mp (hq p hp)).2
    have h₄ := ha p hp
    have h₅ := normalize_iii h₀ hx h₄ (hb p hp)
    have h₆ := h₅.ne ht
    have h₇ := h₅.gap ht (orbit_quotient hx hs)
    have h₈ : (p.2:ℤ)-p.1 ≠ ((q p).2:ℤ)-(q p).1 := by
      intro ht'
      have := move_equal ht (hc p hp) rfl (hb p hp).symm ht'
      omega
    unfold low
    omega

theorem signed_keep_le (hr : 1 < |R|) (hy : y ≠ 0) (x : K) (m n : ℕ) :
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
      exact Prod.ext h ((signed_pow_inj hr hy) (add_left_cancel he))
    · exact (hp' (mem_filter.mpr ⟨hpm,q,hqm,h,he⟩)).elim


def alpha (B C : Finset K) : ℕ := if 0 ∈ B+C then 0 else 1

theorem signed_eq12 (hr : Regular r) (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : y ∉ orbit x (r:K)) (hm : n≤m) :
    let B := geometric x (r:K) m
    let C := geometric y (r:K) n
    m*n ≤ (B+C).card + min (m-1-alpha B C) (n-1) := by
  intro B C
  have he : (rect m n \ later x y (r:K) m n).card + (later x y (r:K) m n).card = m*n := by
    unfold later
    rw [card_sdiff_add_card_eq_card (filter_subset _ _),rect,card_product,card_range,card_range]
  refine he.ge.trans (Nat.add_le_add (signed_keep_le (signed_cast hr.1) hy x m n) ?_)
  unfold alpha
  split
  · next hz =>
    have := later_zero hr hx hz
    omega
  · next hz =>
    have := later_nonzero hr hx hs hm hz
    omega

end Early.SumProduct
