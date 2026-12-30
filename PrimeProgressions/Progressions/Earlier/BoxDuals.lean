import Progressions.Earlier.TerminalBoxes
import Mathlib.Data.Fintype.BigOperators

/-!
# Explicit finite box dual functions

The dual average uses all zero/one vertices except the root, with every shift
translated by the original root shift. Each direction is sampled twice, so the
differences carry precisely the convolution multiplicities used in box norms.
No densification or counting estimate is assumed in this file.
-/

namespace PrimeLattice.BoxDuals
open scoped BigOperators
open TerminalBoxes IndependentBases

noncomputable section

variable {X Y G A I J : Type*} [Fintype X] [Fintype Y]
  [Fintype G] [AddCommGroup G] [Fintype A] [Fintype I] [Fintype J]

local instance : DecidableEq I := Classical.decEq I

abbrev Corner (I : Type*) := Bool × (I → Bool)

def rootCorner (I : Type*) : Corner I := (false, fun _ => false)

theorem card_corner : Fintype.card (Corner I) = 2 ^ (Fintype.card I + 1) := by
  simp [Corner, Fintype.card_prod, pow_succ, mul_comm]

theorem average_comm (F : X → Y → ℝ) :
    average (fun x => average (F x)) = average (fun y => average (fun x => F x y)) := by
  unfold average
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem average_const_mul (c : ℝ) (F : X → ℝ) :
    average (fun x => c * F x) = c * average F := by
  unfold average
  rw [← Finset.mul_sum]
  ring

theorem average_mul_const (F : X → ℝ) (c : ℝ) :
    average (fun x => F x * c) = average F * c := by
  unfold average
  rw [← Finset.sum_mul]
  ring

theorem abs_average_le_average_abs (F : X → ℝ) :
    |average F| ≤ average (fun x => |F x|) := by
  unfold average
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card X)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem abs_average_le_one [Nonempty X] (F : X → ℝ) (hF : ∀ x, |F x| ≤ 1) :
    |average F| ≤ 1 := by
  calc
    _ ≤ average (fun x => |F x|) := abs_average_le_average_abs F
    _ ≤ average (fun _ : X => (1 : ℝ)) := average_mono hF
    _ = 1 := average_const _

def vertexShift (q : A → G) (directions : I → J → G)
    (a₀ a₁ : A) (choices : I → Bool → J) (c : Corner I) : G :=
  (if c.1 then q a₁ else q a₀) + otherCornerShift directions choices c.2

def rootedVertexShift (q : A → G) (directions : I → J → G)
    (a₀ a₁ : A) (choices : I → Bool → J) (c : Corner I) : G :=
  vertexShift q directions a₀ a₁ choices c -
    vertexShift q directions a₀ a₁ choices (rootCorner I)

omit [Fintype G] [Fintype A] [Fintype J] in
/-- The rooted displacement uses one independently sampled difference per direction. -/
theorem rootedVertexShift_eq_differences (q : A → G) (directions : I → J → G)
    (a₀ a₁ : A) (choices : I → Bool → J) (c : Corner I) :
    rootedVertexShift q directions a₀ a₁ choices c =
      (if c.1 then q a₁ - q a₀ else 0) +
        ∑ i, if c.2 i then directions i (choices i true) - directions i (choices i false) else 0 := by
  classical
  unfold rootedVertexShift vertexShift rootCorner otherCornerShift
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  · cases c.1 <;> simp
  · apply Finset.sum_congr rfl
    intro i _
    cases c.2 i <;> simp

/-- The root entry of F is unused; every other entry is a bounded dual input. -/
def dualFunction (q : A → G) (directions : I → J → G)
    (F : Corner I → G → ℝ) (x : G) : ℝ := by
  classical
  exact average (fun choices : I → Bool → J =>
    average (fun a₀ : A => average (fun a₁ : A =>
      ∏ c ∈ Finset.univ.erase (rootCorner I),
        F c (x + rootedVertexShift q directions a₀ a₁ choices c))))

omit [Fintype G] in
theorem dualFunction_abs_le_one [Nonempty A] [Nonempty J]
    (q : A → G) (directions : I → J → G) (F : Corner I → G → ℝ)
    (hF : ∀ c, c ≠ rootCorner I → ∀ x, |F c x| ≤ 1) (x : G) :
    |dualFunction q directions F x| ≤ 1 := by
  classical
  unfold dualFunction
  apply abs_average_le_one
  intro choices
  apply abs_average_le_one
  intro a₀
  apply abs_average_le_one
  intro a₁
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun c _ => abs_nonneg _)
    (fun c hc => hF c (Finset.mem_erase.mp hc).1 _)

/-- Translating the finite base to the root turns pairing with the dual into a cube. -/
theorem rooted_pairing_eq_cube (shift : Corner I → G) (F : Corner I → G → ℝ) :
    average (fun x => F (rootCorner I) x *
      ∏ c ∈ Finset.univ.erase (rootCorner I), F c (x + (shift c - shift (rootCorner I)))) =
      average (fun x => ∏ c, F c (x + shift c)) := by
  classical
  let H : G → ℝ := fun x => ∏ c, F c (x + shift c)
  have hpoint : (fun x => F (rootCorner I) x *
      ∏ c ∈ Finset.univ.erase (rootCorner I), F c (x + (shift c - shift (rootCorner I)))) =
      fun x => H (x - shift (rootCorner I)) := by
    funext x
    dsimp [H]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (rootCorner I))]
    simp only [sub_add_cancel]
    congr 1
    apply Finset.prod_congr rfl
    intro c _
    congr 1
    abel
  rw [hpoint]
  exact average_equiv (Equiv.subRight (shift (rootCorner I))) H

omit [Fintype G] [Fintype A] [Fintype J] in
theorem vertex_product_eq (q : A → G) (directions : I → J → G) (f : G → ℝ)
    (a₀ a₁ : A) (choices : I → Bool → J) (x : G) :
    (∏ c : Corner I, f (x + vertexShift q directions a₀ a₁ choices c)) =
      cornerProduct f (otherCornerShift directions choices) (x + q a₀) *
        cornerProduct f (otherCornerShift directions choices) (x + q a₁) := by
  classical
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [vertexShift, Bool.false_eq_true, ↓reduceIte, cornerProduct, add_assoc]
  ring

omit [Fintype G] in
theorem directionAverage_uniform (q : A → G) (f : G → ℝ)
    (shift : (I → Bool) → G) (x : G) :
    directionAverage (uniformWeight A) q f shift x =
      average (fun a => cornerProduct f shift (x + q a)) := by
  unfold directionAverage uniformWeight average
  rw [← Finset.mul_sum]
  ring

theorem square_average (F : X → ℝ) :
    average F ^ 2 = average (fun x => average (fun y => F x * F y)) := by
  simp only [average_const_mul, average_mul_const]
  ring

/-- The actual box power, with every direction pair and the cyclic base displayed. -/
theorem boxPower_eq_cube (q : A → G) (directions : I → J → G) (f : G → ℝ) :
    boxPower (uniformWeight A) q directions f =
      average (fun choices : I → Bool → J => average (fun a₀ : A => average (fun a₁ : A =>
        average (fun x => ∏ c : Corner I, f (x + vertexShift q directions a₀ a₁ choices c))))) := by
  classical
  unfold boxPower cubeEnergy
  simp only [directionAverage_uniform, square_average]
  congr 1
  funext choices
  rw [average_comm]
  congr 1
  funext a₀
  rw [average_comm]
  congr 1
  funext a₁
  congr 1
  funext x
  exact (vertex_product_eq q directions f a₀ a₁ choices x).symm

/-- Pairing a function with its actual box dual gives its actual box power. -/
theorem pairing_dual_eq_boxPower (q : A → G) (directions : I → J → G) (f : G → ℝ) :
    average (fun x => f x * dualFunction q directions (fun _ => f) x) =
      boxPower (uniformWeight A) q directions f := by
  classical
  rw [boxPower_eq_cube]
  unfold dualFunction
  simp only [← average_const_mul]
  rw [average_comm]
  congr 1
  funext choices
  rw [average_comm]
  congr 1
  funext a₀
  rw [average_comm]
  congr 1
  funext a₁
  exact rooted_pairing_eq_cube (vertexShift q directions a₀ a₁ choices) (fun _ => f)

/-- TZ's averaged dual family: the vertex input functions are fixed across parameters. -/
def averagedDualFunction (q : X → A → G) (directions : X → I → J → G)
    (F : Corner I → G → ℝ) (x : G) : ℝ :=
  average (fun h => dualFunction (q h) (directions h) F x)

omit [Fintype G] in
theorem averagedDualFunction_abs_le_one [Nonempty X] [Nonempty A] [Nonempty J]
    (q : X → A → G) (directions : X → I → J → G) (F : Corner I → G → ℝ)
    (hF : ∀ c, c ≠ rootCorner I → ∀ x, |F c x| ≤ 1) (x : G) :
    |averagedDualFunction q directions F x| ≤ 1 := by
  apply abs_average_le_one
  intro h
  exact dualFunction_abs_le_one _ _ F hF x

/-- Exact pairing with the averaged dual is the average of the actual box powers. -/
theorem pairing_averagedDual_eq_average_boxPower
    (q : X → A → G) (directions : X → I → J → G) (f : G → ℝ) :
    average (fun x => f x * averagedDualFunction q directions (fun _ => f) x) =
      average (fun h => boxPower (uniformWeight A) (q h) (directions h) f) := by
  unfold averagedDualFunction
  simp only [← average_const_mul]
  rw [average_comm]
  simp only [pairing_dual_eq_boxPower]

/-- Mixed pairing is an actual rooted cube, with no boundedness assumptions. -/
theorem pairing_dual_eq_mixed_cube (q : A → G) (directions : I → J → G)
    (F : Corner I → G → ℝ) :
    average (fun x => F (rootCorner I) x * dualFunction q directions F x) =
      average (fun choices : I → Bool → J => average (fun a₀ : A => average (fun a₁ : A =>
        average (fun x => ∏ c : Corner I, F c (x + vertexShift q directions a₀ a₁ choices c))))) := by
  classical
  unfold dualFunction
  simp only [← average_const_mul]
  rw [average_comm]
  congr 1
  funext choices
  rw [average_comm]
  congr 1
  funext a₀
  rw [average_comm]
  congr 1
  funext a₁
  exact rooted_pairing_eq_cube (vertexShift q directions a₀ a₁ choices) F

omit [Fintype G] in
/-- The constant test belongs to the concrete dual family. -/
theorem dualFunction_one [Nonempty A] [Nonempty J]
    (q : A → G) (directions : I → J → G) (x : G) :
    dualFunction q directions (fun _ _ => 1) x = 1 := by
  classical
  unfold dualFunction
  simp only [Finset.prod_const_one, average_const]

omit [Fintype G] in
theorem averagedDualFunction_one [Nonempty X] [Nonempty A] [Nonempty J]
    (q : X → A → G) (directions : X → I → J → G) (x : G) :
    averagedDualFunction q directions (fun _ _ => 1) x = 1 := by
  unfold averagedDualFunction
  simp only [dualFunction_one, average_const]

end
end PrimeLattice.BoxDuals
