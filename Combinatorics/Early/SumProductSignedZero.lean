import Early.SumProductSignedSet

/-! When zero occurs in B + C, the two orbits are negatives of
one another. All repeated sums are then zero. There are at most
n−1 discarded pairs, since their second indices are positive and
distinct. -/
open Finset
open scoped Pointwise
namespace Early.SumProduct

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r : ℚ} {x y R z : K} {m n : ℕ}

theorem zero_negative (hr : R ≠ 0) (hz : 0 ∈ geometric x R m + geometric y R n) :
    y ∈ orbit (-x) R := by
  obtain ⟨u,v,_,_,he⟩ := cross_repr hz
  refine ⟨(u:ℤ)-(v:ℤ),?_⟩
  apply mul_right_cancel₀ (pow_ne_zero v hr)
  rw [←zpow_natCast,mul_assoc,←zpow_add₀ hr,sub_add_cancel,zpow_natCast,zpow_natCast]
  linarith

theorem zero_diff (hr : 1 < |R|) (hx : x ≠ 0)
    {a b : ℕ × ℕ} (ha : mixed x y R a=0) (hb : mixed x y R b=0) :
    a.1+b.2=b.1+a.2 := by
  unfold mixed at ha hb
  apply signed_pow_inj hr hx
  simp only [pow_add]
  linear_combination R^b.2 * ha - R^a.2 * hb

theorem later_zero (hr : Regular r) (hx : x ≠ 0)
    (hz : 0 ∈ geometric x (r:K) m + geometric y (r:K) n) :
    (later x y (r:K) m n).card ≤ n-1 := by
  let T := later x y (r:K) m n
  have ht := signed_cast (K:=K) hr.1
  have hu := zero_negative (signed_ne ht) hz
  choose! q hq hlt he using fun p (hp : p ∈ T) => (mem_filter.mp hp).2
  have hm (p) (hp : p ∈ T) : mixed x y (r:K) p=0 := by
    by_contra hn
    apply no_negative_orbit hr.1 (ne_neg_two hr.2.1) hx
      (a:=(q p).1) (b:=p.1) (c:=p.2) (d:=(q p).2)
      (by exact_mod_cast hlt p hp) _ _ hu
    · simpa [mixed] using he p hp
    · simpa [mixed] using hn
  have h₂ (p) (hp : p ∈ T) : 1≤p.2 := by
    have h := zero_diff ht hx (hm p hp) ((he p hp).symm.trans (hm p hp))
    have := hlt p hp
    omega
  apply le_trans _ (card_range (n-1)).le
  apply card_le_card_of_injOn (fun p => p.2-1)
  · intro p hp
    apply mem_range.mpr
    change p.2-1<n-1
    have := h₂ p hp
    have := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).2
    omega
  · intro p hp t ht' e
    change p.2-1=t.2-1 at e
    have := h₂ p hp
    have := h₂ t ht'
    have := zero_diff ht hx (hm p hp) (hm t ht')
    exact Prod.ext (by omega) (by omega)

end Early.SumProduct
