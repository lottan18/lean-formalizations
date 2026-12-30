import Early.SumIndexTiling

/-! Equality in the fiber count. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Index
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {U S X Y : Finset G}

variable {R : Finset G} {a t : G → ℕ} {h : ℕ} {s c : G}
namespace Tiling
variable (T : Tiling R a t h) (P : Split R a s c)
include T P


theorem equality :
    (∀ x ∈ inner R s, a x = h) ∧
    (∀ z ∈ outer R c, t z = h) ∧
    t s + 1 = a 0 + a s ∧
    t c + 1 = 2 * a s := by
  have h₁ : (∑ x ∈ inner R s, a x) ≤ (inner R s).card * h := by
    simpa using sum_le_sum (s:=inner R s) (g:=fun _ => h) (T.inner_le (s:=s))
  have h₂ : (outer R c).card * h ≤ (∑ x ∈ outer R c, t x) := by
    simpa using sum_le_sum (f:=fun _ => h) (g:=t) (T.outer_le P)
  have h₃ := Nat.mul_le_mul_right h (T.outer_card P)
  have h₄ := T.inner_sum P a
  have h₅ := T.inner_sum P t
  have h₆ := sum_sdiff (f:=t) (right_in_sum T.zero R)
  have h₇ : (∑ x ∈ outer R c, t x) + t c = ∑ x ∈ (R+R) \ R, t x :=
    sum_erase_add _ _ P.cmem
  have h₈ := T.add _ T.zero _ T.zero
  have h₉ := T.add _ T.zero _ P.smem
  rw [zero_add] at h₈ h₉
  have h₁₀ : 2 * (∑ x ∈ inner R s, a x) ≤ (∑ x ∈ inner R s, t x) := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => T.twice _ (mem_erase.mp (mem_erase.mp hi).2).2
      (mem_erase.mp (mem_erase.mp hi).2).1
  have := T.exceptional P
  have := T.total
  refine ⟨?_,?_,by omega,by omega⟩
  · apply (sum_eq_sum_iff_of_le (f:=a) (g:=fun _ => h) (T.inner_le (s:=s))).mp
    simp only [sum_const,smul_eq_mul]
    omega
  intro z hz
  have he : ∀ x ∈ outer R c, h = t x := by
    apply (sum_eq_sum_iff_of_le (f:=fun _ => h) (g:=t) (T.outer_le P)).mp
    simp only [sum_const,smul_eq_mul]
    omega
  exact (he z hz).symm

theorem singleton (hq : 3 ≤ R.card) : a s = 1 := by
  obtain ⟨hi,ho,_⟩ := T.equality P
  have := T.inner_card P
  have := T.outer_card P
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (outer R c).card by omega)
  obtain ⟨x,hx,y,hy,hx',hy',he,ht⟩ := T.witness z (mem_erase.mp hz).2
  have := ho z hz
  have := T.pos _ P.smem
  by_cases hn : x = s
  · have hn' : y ≠ s := fun e => P.special z hz (by rw [← he,hn,e])
    have := hi y (mem_erase.mpr ⟨hn',mem_erase.mpr ⟨hy',hy⟩⟩)
    rw [hn] at ht
    omega
  have := hi x (mem_erase.mpr ⟨hn,mem_erase.mpr ⟨hx',hx⟩⟩)
  have := P.small y hy hy'
  omega

theorem large_sum (hq : 3 ≤ R.card) {x y : G} (hx : x ∈ inner R s) (hy : y ∈ inner R s) :
    x+y ∈ R ∧ (x+y=s → h ≤ 2) := by
  obtain ⟨hi,ho,h₁,h₂⟩ := T.equality P
  have hm := T.add _ (mem_erase.mp (mem_erase.mp hx).2).2 _
    (mem_erase.mp (mem_erase.mp hy).2).2
  rw [hi _ hx,hi _ hy] at hm
  have := T.lower
  have := T.singleton P hq
  constructor
  · by_contra hn
    have hz : x+y ∈ (R+R) \ R := mem_sdiff.mpr ⟨mem_add.mpr
      ⟨_,(mem_erase.mp (mem_erase.mp hx).2).2,_,(mem_erase.mp (mem_erase.mp hy).2).2,rfl⟩,hn⟩
    by_cases he : x+y=c
    · rw [he] at hm
      omega
    rw [ho _ (mem_erase.mpr ⟨he,hz⟩)] at hm
    omega
  intro e
  rw [e] at hm
  have := T.max₀
  omega

end Tiling
end Early.SumProduct.Index
end
