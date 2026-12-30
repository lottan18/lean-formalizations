import Early.SumIndexQuotient

/-! The fiber count in the proof of Hamidoune and Plagne, equation
(13). We keep the bound for each class separately for the equality
case. The class containing both endpoints may have h+1 elements. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Index
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {U S X Y : Finset G}

structure Tiling (R : Finset G) (a t : G → ℕ) (h : ℕ) : Prop where
  lower : 2 ≤ h
  zero : 0 ∈ R
  size : 7 ≤ ∑ x ∈ R, a x
  space : 2 * R.card ≤ (R+R).card + 1
  dense : R.card * h + 2 ≤ (∑ x ∈ R, a x) + h
  total : (∑ x ∈ R+R, t x) + 3 ≤ 3 * ∑ x ∈ R, a x
  pos : ∀ x ∈ R, 1 ≤ a x
  max₀ : a 0 ≤ h+1
  max : ∀ x ∈ R, x ≠ 0 → a x ≤ h
  add : ∀ x ∈ R, ∀ y ∈ R, a x + a y ≤ t (x+y) + 1
  twice : ∀ x ∈ R, x ≠ 0 → 2 * a x ≤ t x

variable {R : Finset G} {a t : G → ℕ} {h : ℕ} {s c : G}

structure Split (R : Finset G) (a : G → ℕ) (s c : G) : Prop where
  smem : s ∈ R
  sne : s ≠ 0
  small : ∀ x ∈ R, x ≠ 0 → a s ≤ a x
  cmem : c ∈ (R+R) \ R
  special : ∀ z ∈ ((R+R) \ R).erase c, z ≠ s+s

abbrev inner (R : Finset G) (s : G) := (R.erase 0).erase s
abbrev outer (R : Finset G) (c : G) := ((R+R) \ R).erase c

namespace Tiling
variable (T : Tiling R a t h) (P : Split R a s c)

include T in
theorem split (hr : 2 ≤ R.card) : ∃ s c, Split R a s c := by
  have := card_erase_add_one T.zero
  obtain ⟨s,hs,hmin⟩ := exists_min_image (R.erase 0) a (card_pos.mp (by omega))
  have := card_sdiff_add_card_eq_card (right_in_sum T.zero R)
  have := T.space
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < ((R+R) \ R).card by omega)
  obtain ⟨hn,hs'⟩ := mem_erase.mp hs
  have h (x) (hx : x ∈ R) (hx' : x ≠ 0) := hmin x (mem_erase.mpr ⟨hx',hx⟩)
  by_cases he : s+s ∈ (R+R) \ R
  · exact ⟨s,s+s,hs',hn,h,he,fun _ hz => (mem_erase.mp hz).1⟩
  exact ⟨s,d,hs',hn,h,hd,fun _ hz eq => he (eq ▸ (mem_erase.mp hz).2)⟩

include T P

theorem inner_card : (inner R s).card + 2 = R.card := by
  have := card_erase_add_one T.zero
  have := card_erase_add_one (mem_erase.mpr ⟨P.sne,P.smem⟩)
  unfold inner
  omega

theorem inner_sum (v : G → ℕ) :
    (∑ x ∈ inner R s, v x) + v s + v 0 = ∑ x ∈ R, v x := by
  rw [inner,sum_erase_add _ _ (mem_erase.mpr ⟨P.sne,P.smem⟩),sum_erase_add _ _ T.zero]

theorem outer_card : (inner R s).card ≤ (outer R c).card := by
  have := T.inner_card P
  have := card_erase_add_one P.cmem
  have := card_sdiff_add_card_eq_card (right_in_sum T.zero R)
  have := T.space
  unfold outer
  omega

omit P in
theorem inner_le (x) (hx : x ∈ inner R s) : a x ≤ h :=
  T.max x (mem_erase.mp (mem_erase.mp hx).2).2 (mem_erase.mp (mem_erase.mp hx).2).1

theorem pair (x) (hx : x ∈ inner R s) : h+1 ≤ a x + a s := by
  have h₁ := card_erase_add_one hx
  have h₂ := sum_erase_add _ a hx
  have h₃ := T.inner_card P
  have h₄ := T.inner_sum P a
  have h₅ := T.dense
  have h₆ := T.max₀
  have h₇ : ((inner R s).erase x).card * h + 3 * h = R.card*h := by
    rw [← add_mul,show ((inner R s).erase x).card + 3 = R.card by omega]
  have h₈ : (∑ i ∈ (inner R s).erase x, a i) ≤ ((inner R s).erase x).card * h := by
    rw [← sum_const_nat (f := fun _ : G => h) (fun _ _ => rfl)]
    exact sum_le_sum fun i hi => T.inner_le i (mem_erase.mp hi).2
  omega

omit P in
theorem witness (z) (hz : z ∈ (R+R) \ R) :
    ∃ x ∈ R, ∃ y ∈ R, x ≠ 0 ∧ y ≠ 0 ∧ x+y=z ∧ a x + a y ≤ t z + 1 := by
  obtain ⟨hz',hn⟩ := mem_sdiff.mp hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz'
  exact ⟨x,hx,y,hy,fun e => hn (by rwa [e,zero_add]),fun e => hn (by rwa [e,add_zero]),
    rfl,T.add _ hx _ hy⟩

theorem exceptional : 2 * a s ≤ t c + 1 := by
  obtain ⟨x,hx,y,hy,hx',hy',_,he⟩ := T.witness c P.cmem
  have := P.small x hx hx'
  have := P.small y hy hy'
  omega

theorem outer_le (z) (hz : z ∈ outer R c) : h ≤ t z := by
  obtain ⟨x,hx,y,hy,hx',hy',he,ht⟩ := T.witness z (mem_erase.mp hz).2
  by_cases hn : x = s
  · have hn' : y ≠ s := fun h => P.special z hz (by rw [← he,hn,h])
    have := T.pair P y (mem_erase.mpr ⟨hn',mem_erase.mpr ⟨hy',hy⟩⟩)
    rw [hn] at ht
    omega
  have := T.pair P x (mem_erase.mpr ⟨hn,mem_erase.mpr ⟨hx',hx⟩⟩)
  have := P.small y hy hy'
  omega

end Tiling
end Early.SumProduct.Index
end
