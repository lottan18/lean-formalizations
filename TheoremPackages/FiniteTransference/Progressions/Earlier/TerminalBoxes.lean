import Progressions.Earlier.IndependentBases
import Progressions.Earlier.KernelApproximation
import Mathlib.Data.Fintype.Prod

/-!
# Convolution monotonicity for actual finite box cubes

One direction is distinguished; all remaining zero/one corners are explicitly
indexed. After conditioning on the other direction pairs, its cube is a square
of an average. Jensen and translation invariance therefore prove convolution
monotonicity directly. No abstract norm inequality or scalar counting theorem is
assumed here.
-/

namespace PrimeLattice.TerminalBoxes
open scoped BigOperators
open PrimeLattice.IndependentBases

noncomputable section

variable {G A B Ω I J : Type*} [Fintype G] [AddCommGroup G]
  [Fintype A] [Fintype B] [Fintype Ω] [Fintype I] [Fintype J]

def uniformWeight (A : Type*) [Fintype A] (_ : A) : ℝ := (Fintype.card A : ℝ)⁻¹

theorem uniformWeight_nonneg (a : A) : 0 ≤ uniformWeight A a := by
  unfold uniformWeight
  positivity

theorem uniformWeight_sum [Nonempty A] : (∑ a : A, uniformWeight A a) = 1 := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniformWeight, hc]

theorem average_mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : average f ≤ average g := by
  unfold average
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (by positivity)

theorem average_nonneg (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) : 0 ≤ average f := by
  unfold average
  exact div_nonneg (Finset.sum_nonneg fun a _ => hf a) (by positivity)

theorem average_sum (w : B → ℝ) (f : B → A → ℝ) :
    average (fun a => ∑ b, w b * f b a) = ∑ b, w b * average (f b) := by
  unfold average
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum]
  ring

def cornerProduct (f : G → ℝ) (shift : Ω → G) (x : G) : ℝ :=
  ∏ ω, f (x + shift ω)

def directionAverage (w : A → ℝ) (q : A → G) (f : G → ℝ)
    (shift : Ω → G) (x : G) : ℝ :=
  ∑ a, w a * cornerProduct f shift (x + q a)

def cubeEnergy (w : A → ℝ) (q : A → G) (f : G → ℝ) (shift : Ω → G) : ℝ :=
  average (fun x => (directionAverage w q f shift x) ^ 2)

omit [Fintype G] in
/-- Expanding the square gives the two independent corners of the first direction. -/
theorem directionAverage_sq (w : A → ℝ) (q : A → G) (f : G → ℝ)
    (shift : Ω → G) (x : G) :
    (directionAverage w q f shift x) ^ 2 =
      ∑ a, ∑ a', w a * w a' *
        ∏ ω, (f (x + q a + shift ω) * f (x + q a' + shift ω)) := by
  classical
  unfold directionAverage
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a' _
  rw [Finset.prod_mul_distrib]
  unfold cornerProduct
  ring

omit [Fintype G] in
theorem directionAverage_convolution (w : A → ℝ) (v : B → ℝ)
    (q : A → G) (r : B → G) (f : G → ℝ) (shift : Ω → G) (x : G) :
    directionAverage (fun ab : A × B => w ab.1 * v ab.2)
      (fun ab => q ab.1 + r ab.2) f shift x =
        ∑ b, v b * directionAverage w q f shift (x + r b) := by
  classical
  unfold directionAverage
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [show x + (q a + r b) = (x + r b) + q a by abel]
  ring

/-- Adding an independent probability-distributed shift contracts the cube energy. -/
theorem cubeEnergy_convolution_le (w : A → ℝ) (v : B → ℝ)
    (hv : ∀ b, 0 ≤ v b) (hvsum : ∑ b, v b = 1)
    (q : A → G) (r : B → G) (f : G → ℝ) (shift : Ω → G) :
    cubeEnergy (fun ab : A × B => w ab.1 * v ab.2)
      (fun ab => q ab.1 + r ab.2) f shift ≤ cubeEnergy w q f shift := by
  unfold cubeEnergy
  simp_rw [directionAverage_convolution]
  calc
    _ ≤ average (fun x => ∑ b, v b * (directionAverage w q f shift (x + r b)) ^ 2) := by
      apply average_mono
      intro x
      have hc := weighted_cauchy_schwarz v hv
        (fun b => directionAverage w q f shift (x + r b)) (fun _ => 1)
      simpa [hvsum] using hc
    _ = ∑ b, v b * average (fun x => (directionAverage w q f shift (x + r b)) ^ 2) :=
      average_sum v _
    _ = ∑ b, v b * average (fun x => (directionAverage w q f shift x) ^ 2) := by
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      exact average_equiv (Equiv.addRight (r b))
        (fun x => (directionAverage w q f shift x) ^ 2)
    _ = _ := by rw [← Finset.sum_mul, hvsum, one_mul]

/-- The other vertices and their independent zero/one direction choices. -/
def otherCornerShift (directions : I → J → G) (choices : I → Bool → J)
    (ω : I → Bool) : G := ∑ i, directions i (choices i (ω i))

/-- The actual box cube with one distinguished direction and all other directions. -/
def boxPower (w : A → ℝ) (q : A → G) (directions : I → J → G) (f : G → ℝ) : ℝ :=
  by
    classical
    exact average (fun choices : I → Bool → J => cubeEnergy w q f (otherCornerShift directions choices))

/-- Convolution multiplicities are kept through the product index `A × B`. -/
theorem boxPower_convolution_le (w : A → ℝ) (v : B → ℝ)
    (hv : ∀ b, 0 ≤ v b) (hvsum : ∑ b, v b = 1)
    (q : A → G) (r : B → G) (directions : I → J → G) (f : G → ℝ) :
    boxPower (fun ab : A × B => w ab.1 * v ab.2)
      (fun ab => q ab.1 + r ab.2) directions f ≤ boxPower w q directions f := by
  classical
  unfold boxPower
  apply average_mono
  intro choices
  exact cubeEnergy_convolution_le w v hv hvsum q r f _

theorem boxPower_nonneg (w : A → ℝ) (q : A → G) (directions : I → J → G)
    (f : G → ℝ) : 0 ≤ boxPower w q directions f := by
  classical
  apply average_nonneg
  intro choices
  exact average_nonneg _ fun x => sq_nonneg _

/-- The standard root corresponding to one distinguished and `card I` other directions. -/
def boxNorm (q : A → G) (directions : I → J → G) (f : G → ℝ) : ℝ :=
  (boxPower (uniformWeight A) q directions f) ^ ((2 : ℝ) ^ (Fintype.card I + 1))⁻¹

/-- Uniform finite multisets convolve using their product index, with no loss of multiplicity. -/
theorem boxPower_multiset_convolution_le [Nonempty B]
    (q : A → G) (r : B → G) (directions : I → J → G) (f : G → ℝ) :
    boxPower (uniformWeight (A × B)) (fun ab => q ab.1 + r ab.2) directions f ≤
      boxPower (uniformWeight A) q directions f := by
  have heq : uniformWeight (A × B) =
      fun ab : A × B => uniformWeight A ab.1 * uniformWeight B ab.2 := by
    funext ab
    simp [uniformWeight, Fintype.card_prod, mul_comm]
  rw [heq]
  exact boxPower_convolution_le _ _ uniformWeight_nonneg uniformWeight_sum q r directions f

/-- Actual finite box-norm convolution monotonicity, derived from the cube sums above. -/
theorem boxNorm_multiset_convolution_le [Nonempty B]
    (q : A → G) (r : B → G) (directions : I → J → G) (f : G → ℝ) :
    boxNorm (fun ab : A × B => q ab.1 + r ab.2) directions f ≤
      boxNorm q directions f := by
  unfold boxNorm
  apply Real.rpow_le_rpow (boxPower_nonneg _ _ _ _)
    (boxPower_multiset_convolution_le q r directions f)
  positivity

theorem cubeEnergy_translate_direction (w : A → ℝ) (q : A → G)
    (c : G) (f : G → ℝ) (shift : Ω → G) :
    cubeEnergy w (fun a => q a + c) f shift = cubeEnergy w q f shift := by
  have heq : directionAverage w (fun a => q a + c) f shift =
      fun x => directionAverage w q f shift (x + c) := by
    funext x
    unfold directionAverage
    apply Finset.sum_congr rfl
    intro a _
    rw [show x + (q a + c) = (x + c) + q a by abel]
  unfold cubeEnergy
  rw [heq]
  exact average_equiv (Equiv.addRight c)
    (fun x => (directionAverage w q f shift x) ^ 2)

theorem boxNorm_translate_direction (q : A → G) (c : G)
    (directions : I → J → G) (f : G → ℝ) :
    boxNorm (fun a => q a + c) directions f = boxNorm q directions f := by
  classical
  unfold boxNorm boxPower
  simp only [cubeEnergy_translate_direction]

/-- `[2M+1]` is exactly a translated copy of `[-M,M]`, as an indexed multiset. -/
theorem positive_fine_interval_eq_symmetric (M : ℕ) (P : G)
    (directions : I → J → G) (f : G → ℝ) :
    boxNorm (fun a : Fin (2 * M + 1) => ((a.val : ℤ) + 1) • P) directions f =
      boxNorm (fun a : Fin (2 * M + 1) => ((a.val : ℤ) - (M : ℤ)) • P) directions f := by
  have heq : (fun a : Fin (2 * M + 1) => ((a.val : ℤ) + 1) • P) =
      fun a => ((a.val : ℤ) - (M : ℤ)) • P + ((M : ℤ) + 1) • P := by
    funext a
    rw [← add_zsmul]
    congr 1
    ring
  rw [heq]
  exact boxNorm_translate_direction _ _ _ _

end
end PrimeLattice.TerminalBoxes
