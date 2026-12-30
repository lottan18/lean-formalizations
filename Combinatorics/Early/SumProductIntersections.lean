import Early.SumProductSidon

/-! Equations (10) and (11). A common translate in the four indices
is pinned down by their minimum. We count available positions of this
minimum and use the fact that at least one index is larger. -/
open Finset
open scoped Pointwise
namespace Early.SumProduct

def low (a b c d : ℕ) := min (min a b) (min c d)

theorem Shift.pin {a b c d e f g h : ℕ} (hs : Shift a b c d e f g h)
    (he : low a b c d = low e f g h) : a=e ∧ b=f ∧ c=g ∧ d=h := by
  unfold Shift at hs
  unfold low at he
  omega

theorem family_bound {α : Type*} {T : Finset α} {k : ℕ} (a b c d : α → ℕ)
    (hf : ∀ x ∈ T, ∀ y ∈ T, Shift (a x) (b x) (c x) (d x) (a y) (b y) (c y) (d y))
    (hp : ∀ x ∈ T, ∀ y ∈ T, a x=a y → b x=b y → c x=c y → d x=d y → x=y)
    (hl : ∀ x ∈ T, low (a x) (b x) (c x) (d x) < k) : T.card ≤ k := by
  let i := fun x => low (a x) (b x) (c x) (d x)
  have hi : Set.InjOn i (T : Set α) := by
    intro x hx y hy he
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (hf x hx y hy).pin he
    exact hp x hx y hy h₁ h₂ h₃ h₄
  exact (card_le_card_of_injOn (t := range k) i (fun x hx => mem_range.mpr (hl x hx)) hi).trans
    (card_range k).le

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r : ℚ} {x y R z : K} {m n : ℕ}

omit [IsStrictOrderedRing K] in
theorem cross_repr (hz : z ∈ geometric x R m + geometric y R n) :
    ∃ a b : ℕ, a < m ∧ b < n ∧ x*R^a+y*R^b = z := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  exact ⟨a,b,mem_range.mp ha,mem_range.mp hb,rfl⟩

omit [IsStrictOrderedRing K] in
theorem sorted_repr (hz : z ∈ geometric x R m + geometric x R m) :
    ∃ a b : ℕ, a ≤ b ∧ b < m ∧ x*R^a+x*R^b = z := by
  obtain ⟨a,b,ha,hb,rfl⟩ := cross_repr hz
  rcases le_total a b with h|h
  · exact ⟨a,b,h,hb,rfl⟩
  · exact ⟨b,a,h,ha,add_comm _ _⟩

theorem equation_10 (hr : 1 < r) (hn : r ≠ 2) (hx : x ≠ 0)
    (hs : Separate x y (r:K)) (hm : n ≤ m) :
    let B := geometric x (r:K) m
    let C := geometric y (r:K) n
    ((B+B) ∩ (C+C)).card ≤ min (m-1) n := by
  intro B C
  let T := (B+B) ∩ (C+C)
  choose! a b hab hb hB using fun z (hz : z ∈ T) => sorted_repr (mem_inter.mp hz).1
  choose! c d hcd hd hC using fun z (hz : z ∈ T) => sorted_repr (mem_inter.mp hz).2
  have he (z : K) (hz : z ∈ T) := (hB z hz).trans (hC z hz).symm
  apply family_bound (T := T) a b c d
  · intro z hz w hw
    exact plus_family hr hn hx hs (hab z hz) (hcd z hz) (hab w hw) (hcd w hw)
      (he z hz) (he w hw)
  · intro z hz w hw ha hb _ _
    rw [←hB z hz,←hB w hw,ha,hb]
  · intro z hz
    have := plus_gap (cast_ratio hr) hs (he z hz)
    have := hab z hz
    have := hb z hz
    have := hcd z hz
    have := hd z hz
    unfold low
    omega

theorem equation_11 (hr : 1 < r) (hn : r ≠ 2) (hx : x ≠ 0)
    (hs : Separate x y (r:K)) (m n : ℕ) :
    let B := geometric x (r:K) m
    let C := geometric y (r:K) n
    ((B+B) ∩ (B+C)).card ≤ min (m-1) n := by
  intro B C
  let T := (B+B) ∩ (B+C)
  choose! a b hab hb hB using fun z (hz : z ∈ T) => sorted_repr (mem_inter.mp hz).1
  choose! c d hc hd hC using fun z (hz : z ∈ T) => cross_repr (mem_inter.mp hz).2
  have he (z : K) (hz : z ∈ T) := (hB z hz).trans (hC z hz).symm
  apply family_bound (T := T) a b c d
  · intro z hz w hw
    exact mixed_family hr hn hx hs (hab z hz) (hab w hw) (he z hz) (he w hw)
  · intro z hz w hw ha hb _ _
    rw [←hB z hz,←hB w hw,ha,hb]
  · intro z hz
    have := mixed_gap hs (he z hz)
    have := hab z hz
    have := hb z hz
    have := hc z hz
    have := hd z hz
    unfold low
    omega

end Early.SumProduct
