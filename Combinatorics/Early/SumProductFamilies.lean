import Early.SumProductCross

/-! The three single families of coincidences in §3.1.
We use the same cross products as in Lemma 3.5. The starting
points lie in an arbitrary ordered field, including the reals.
The common ratio here is positive, rational and different from 2. -/
open Finset
namespace Early.SumProduct

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def geometric (x r : K) (n : ℕ) : Finset K := (range n).image (fun i => x*r^i)

def Separate (x y R : K) := ∀ i j : ℕ, x*R^i ≠ y*R^j

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem Separate.symm {x y R : K} (hs : Separate x y R) : Separate y x R :=
  fun _ _ => (hs _ _).symm

variable {x y R : K} {r : ℚ} {a b c d e f g h : ℕ}

theorem cast_ratio (hr : 1 < r) : 1 < (r:K) := by exact_mod_cast hr

theorem gp_strict (hx : 0 < x) (hr : 1 < R) : StrictMono (fun i : ℕ => x*R^i) :=
  fun _ _ h => mul_lt_mul_of_pos_left (pow_right_strictMono₀ hr h) hx

theorem gp_card (hx : 0 < x) (hr : 1 < R) (n : ℕ) : (geometric x R n).card = n := by
  rw [geometric,card_image_of_injective _ (gp_strict hx hr).injective,card_range]

theorem gp_pos (hx : 0 < x) (hr : 1 < R) {n : ℕ} {t : K}
    (h : t ∈ geometric x R n) : 0 < t := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact mul_pos hx (pow_pos (by linarith) i)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem gap_product (R : K) (hg : b+c=d+a) :
    R^b*R^c = R^d*R^a := by rw [←pow_add,←pow_add,hg]

theorem plus_gap (hr : 1 < R) (hs : Separate x y R)
    (he : x*R^a+x*R^b = y*R^c+y*R^d) : b+c ≠ d+a := by
  intro hg
  have hp : 0 < R := by linarith
  apply hs a c
  apply mul_right_cancel₀ (show R^a + R^b ≠ 0 by positivity)
  linear_combination R^a * he - y * gap_product R hg

theorem minus_gap (hr : 1 < R) (hs : Separate x y R) (hab : a < b)
    (he : x*R^b+y*R^c = x*R^a+y*R^d) : b+c ≠ d+a := by
  intro hg
  apply hs a c
  apply mul_right_cancel₀ (sub_ne_zero.mpr (pow_right_strictMono₀ hr hab).ne')
  linear_combination R^a * he - y * gap_product R hg

theorem mixed_gap (hs : Separate x y R)
    (he : x*R^a+x*R^b = x*R^c+y*R^d) : a ≠ c ∧ b ≠ c := by
  constructor
  · rintro rfl
    exact hs b d (add_left_cancel he)
  · rintro rfl
    rw [add_comm (x*R^a)] at he
    exact hs a d (add_left_cancel he)

theorem plus_family (hr : 1 < r) (hn : r ≠ 2) (hx : x ≠ 0)
    (hs : Separate x y (r:K)) (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f) (hgh : g ≤ h)
    (h₁ : x*(r:K)^a+x*(r:K)^b = y*(r:K)^c+y*(r:K)^d)
    (h₂ : x*(r:K)^e+x*(r:K)^f = y*(r:K)^g+y*(r:K)^h) : Shift a b c d e f g h := by
  refine (plus_cross hr hn hab hcd hef hgh ?_).resolve_left (plus_gap (cast_ratio hr) hs h₁)
  apply Rat.cast_injective (α := K)
  push_cast
  apply mul_left_cancel₀ hx
  linear_combination ((r:K)^g+(r:K)^h) * h₁ - ((r:K)^c+(r:K)^d) * h₂

theorem minus_family (hr : 1 < r) (hn : r ≠ 2) (hx : x ≠ 0)
    (hs : Separate x y (r:K)) (hab : a < b) (hcd : c < d) (hef : e < f) (hgh : g < h)
    (h₁ : x*(r:K)^b+y*(r:K)^c = x*(r:K)^a+y*(r:K)^d)
    (h₂ : x*(r:K)^f+y*(r:K)^g = x*(r:K)^e+y*(r:K)^h) : Shift a b c d e f g h := by
  refine (minus_cross hr hn hab hcd hef hgh ?_).resolve_left (minus_gap (cast_ratio hr) hs hab h₁)
  apply Rat.cast_injective (α := K)
  push_cast
  apply mul_left_cancel₀ hx
  linear_combination ((r:K)^h-(r:K)^g) * h₁ - ((r:K)^d-(r:K)^c) * h₂

theorem mixed_family (hr : 1 < r) (hn : r ≠ 2) (hx : x ≠ 0)
    (hs : Separate x y (r:K)) (hab : a ≤ b) (hef : e ≤ f)
    (h₁ : x*(r:K)^a+x*(r:K)^b = x*(r:K)^c+y*(r:K)^d)
    (h₂ : x*(r:K)^e+x*(r:K)^f = x*(r:K)^g+y*(r:K)^h) : Shift a b c d e f g h := by
  obtain ⟨h₃,h₄⟩ := mixed_gap hs h₁
  refine mixed_cross hr hn hab hef h₃ h₄ ?_
  apply Rat.cast_injective (α := K)
  push_cast
  apply mul_left_cancel₀ hx
  linear_combination (r:K)^h * h₁ - (r:K)^d * h₂

end Early.SumProduct
