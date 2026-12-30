import Early.SumProductTypeI
import Early.SumProductTypeIII
import Early.SumProductRational

/-! Passage from normalized equations to whole orbits.
The four indices in a coincidence are translated simultaneously. -/
open scoped Pointwise
namespace Early.SumProduct

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x y z w R : K} {r : ℚ} {a b c d e f g h : ℤ}

def Regular (r : ℚ) := 1 < |r| ∧ |r| ≠ 2 ∧ r ≠ -3 ∧ r ≠ -3/2

def Parallel (a b c d e f g h : ℤ) := b-a=f-e ∧ c-a=g-e ∧ d-a=h-e

theorem Parallel.shift {a b c d e f g h : ℕ} (hp : Parallel a b c d e f g h) :
    Shift a b c d e f g h := by
  unfold Parallel at hp
  unfold Shift
  omega

section Field
omit [LinearOrder K] [IsStrictOrderedRing K]

theorem self_orbit (x R : K) : x ∈ orbit x R := ⟨0,by simp⟩

theorem orbit_scale (hr : R ≠ 0) (hy : y ∈ orbit x R) (i : ℤ) :
    y*R^i ∈ orbit x R := by
  obtain ⟨j,rfl⟩ := hy
  exact ⟨j+i,by rw [zpow_add₀ hr,mul_assoc]⟩

theorem orbit_eq (hr : R ≠ 0) (hy : y ∈ orbit x R) : orbit y R = orbit x R := by
  obtain ⟨j,rfl⟩ := hy
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨j+i,by rw [zpow_add₀ hr,mul_assoc]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i-j,by rw [mul_assoc,←zpow_add₀ hr,add_sub_cancel]⟩

theorem orbit_flip (hr : R ≠ 0) (hs : y ∉ orbit x R) : x ∉ orbit y R := by
  intro hx
  apply hs
  rw [orbit_eq hr hx]
  exact self_orbit _ _

theorem orbit_quotient (hx : x ≠ 0) (hs : y ∉ orbit x R) : y/x ∉ orbit 1 R := by
  rintro ⟨i,hi⟩
  apply hs
  refine ⟨i,?_⟩
  rw [one_mul,div_eq_iff hx] at hi
  rwa [mul_comm]

theorem orbit_minus_quotient (hx : x ≠ 0) (hs : y ∉ orbit (-x) R) : y/x ∉ orbit (-1) R := by
  rintro ⟨i,hi⟩
  apply hs
  refine ⟨i,?_⟩
  rw [neg_one_mul,div_eq_iff hx] at hi
  rw [hi,neg_mul,neg_mul,mul_comm]

theorem move_index (hr : R ≠ 0) (x : K) (a b : ℤ) : x*R^a*R^(b-a)=x*R^b := by
  rw [mul_assoc,←zpow_add₀ hr,add_sub_cancel]

theorem move_sum (hr : R ≠ 0) (hz : x*R^a+y*R^b=z)
    (hw : x*R^e+y*R^f=w) (hp : b-a=f-e) : w=z*R^(e-a) := by
  rw [←hz,←hw,add_mul,move_index hr,show e-a=f-b by omega,move_index hr]

theorem orbit_cancel (hr : R ≠ 0) (hs : y ∉ orbit x R) (a b : ℤ) :
    x*R^a ≠ y*R^b := by
  intro he
  apply hs
  refine ⟨a-b,?_⟩
  apply mul_right_cancel₀ (zpow_ne_zero b hr)
  rw [mul_assoc,←zpow_add₀ hr,sub_add_cancel,he]

theorem normalize_i (hr : R ≠ 0) (hx : x ≠ 0) (hab : a≤b) (hcd : c≤d)
    (he : x*R^a+x*R^b=y*R^c+y*R^d) : TypeI R (y/x) (b-a) (d-a) (c-a) := by
  refine ⟨by omega,by omega,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hx (zpow_ne_zero a hr))
  rw [mul_add,mul_one,move_index hr,←mul_assoc,mul_add,move_index hr,move_index hr]
  field_simp
  linear_combination he

theorem normalize_ii (hr : R ≠ 0) (hx : x ≠ 0) (hab : a≤b)
    (he : x*R^a+x*R^b=x*R^c+y*R^d) : TypeII R (y/x) (b-a) (c-a) (d-a) := by
  refine ⟨by omega,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hx (zpow_ne_zero a hr))
  rw [mul_add,mul_one,move_index hr,mul_add,move_index hr,←mul_assoc (x*R^a),move_index hr]
  field_simp
  linear_combination he

theorem normalize_iii (hr : R ≠ 0) (hx : x ≠ 0) (hab : a<b)
    (he : x*R^b+y*R^c=x*R^a+y*R^d) : TypeIII R (y/x) (b-a) (d-a) (c-a) := by
  refine ⟨by omega,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hx (zpow_ne_zero a hr))
  rw [mul_sub,mul_one,move_index hr,←mul_assoc,mul_sub,move_index hr,move_index hr]
  field_simp
  linear_combination he

end Field


theorem signed_identity (hr : 1 < |R|) (hx : x ≠ 0) (he : x*R^a=x*R^b) : a=b :=
  signed_inj hr (mul_left_cancel₀ hx he)

theorem move_equal (hr : 1 < |R|) (hz : z ≠ 0)
    (h₁ : x*R^a+y*R^b=z) (h₂ : x*R^e+y*R^f=z) (hp : b-a=f-e) : a=e ∧ b=f := by
  have h := move_sum (signed_ne hr) h₁ h₂ hp
  have := signed_identity hr hz (show z*R^(0:ℤ)=z*R^(e-a) by simpa using h)
  omega

theorem no_negative_orbit (hr : 1 < |r|) (hn : r ≠ -2) (hx : x ≠ 0)
    (hab : a<b) (he : x*(r:K)^b+y*(r:K)^c=x*(r:K)^a+y*(r:K)^d)
    (hz : x*(r:K)^b+y*(r:K)^c ≠ 0) : y ∉ orbit (-x) (r:K) := by
  rintro ⟨i,rfl⟩
  have h := signed_ne (signed_cast (K:=K) hr)
  have hu : r^b+r^(i+d)=r^a+r^(i+c) := by
    apply Rat.cast_injective (α:=K)
    push_cast
    apply mul_left_cancel₀ hx
    rw [zpow_add₀ h,zpow_add₀ h]
    linarith
  have := signed_pair hr hn hu
  apply hz
  rw [show b=i+c by omega,zpow_add₀ h]
  ring

theorem parallel_i (hr : Regular r) (hx : x ≠ 0) (hs : y ∉ orbit x (r:K))
    (hab : a≤b) (hcd : c≤d) (hef : e≤f) (hgh : g≤h)
    (h₁ : x*(r:K)^a+x*(r:K)^b=y*(r:K)^c+y*(r:K)^d)
    (h₂ : x*(r:K)^e+x*(r:K)^f=y*(r:K)^g+y*(r:K)^h) : Parallel a b c d e f g h := by
  obtain ⟨ht,hn,h₃,_⟩ := hr
  have h₀ := signed_ne (signed_cast (K:=K) ht)
  have hu := lemma_3_5_i ht hn (orbit_quotient hx hs) (fun hh => h₃ hh.1)
    (normalize_i h₀ hx hab hcd h₁) (normalize_i h₀ hx hef hgh h₂)
  exact ⟨hu.1,hu.2.2,hu.2.1⟩

theorem parallel_ii (hr : Regular r) (hx : x ≠ 0) (hs : y ∉ orbit x (r:K))
    (hab : a≤b) (hef : e≤f)
    (h₁ : x*(r:K)^a+x*(r:K)^b=x*(r:K)^c+y*(r:K)^d)
    (h₂ : x*(r:K)^e+x*(r:K)^f=x*(r:K)^g+y*(r:K)^h) : Parallel a b c d e f g h := by
  obtain ⟨ht,hn,h₃,h₄⟩ := hr
  have h₀ := signed_ne (signed_cast (K:=K) ht)
  exact lemma_3_5_ii ht hn (orbit_quotient hx hs)
    (fun hh => hh.elim (fun u => h₃ u.1) (fun u => h₄ u.1))
    (normalize_ii h₀ hx hab h₁) (normalize_ii h₀ hx hef h₂)

theorem parallel_iii (hr : 1 < |r|) (hn : r ≠ -2) (hx : x ≠ 0) (hs : y ∉ orbit x (r:K))
    (hab : a<b) (hef : e<f)
    (h₁ : x*(r:K)^b+y*(r:K)^c=x*(r:K)^a+y*(r:K)^d)
    (h₂ : x*(r:K)^f+y*(r:K)^g=x*(r:K)^e+y*(r:K)^h)
    (hz : x*(r:K)^b+y*(r:K)^c ≠ 0) : Parallel a b c d e f g h := by
  have h₀ := signed_ne (signed_cast (K:=K) hr)
  have hu := lemma_3_5_iii hr hn (orbit_quotient hx hs)
    (orbit_minus_quotient hx (no_negative_orbit hr hn hx hab h₁ hz))
    (normalize_iii h₀ hx hab h₁) (normalize_iii h₀ hx hef h₂)
  exact ⟨hu.1,hu.2.2,hu.2.1⟩

end Early.SumProduct
