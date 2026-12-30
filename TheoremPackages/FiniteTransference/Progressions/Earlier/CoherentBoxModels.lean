import Progressions.Earlier.BoundedCoherentModel
import Progressions.Earlier.BoxDuals
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Coherent models for the two concrete Tao--Ziegler dual families

Source: Tao--Ziegler, arXiv:1603.07817v1 (25 March 2016), Proposition 3.4.
The source input below is only its finite-accuracy product orthogonality for
the displayed progression and averaged polynomial duals. The polynomial
vertex inputs are independent of the averaging parameter.

Applying this source input to actual primes still requires all of Section 3's
parameter hypotheses: the chosen orders, sufficiently small fixed kappa,
the W-trick majorant, the allowed M range, polynomial degrees/coefficient
bounds, progression length and maximum stride. No such hypotheses are
silently removed by the finite algebraic theorems here.

Proposition 3.7 and Corollary 3.9 are not treated as an arbitrary-test norm
upgrade. Their application to a coherent model requires the concrete
densification argument; the final exact box-power identities delimit it.
-/

namespace PrimeLattice.CoherentBoxModels

open scoped BigOperators
open BoxDuals TerminalBoxes IndependentBases Coherent

noncomputable section

def BoundedVertices (D : ℕ) (G : Type*) :=
  { F : Corner (Fin D) → G → ℝ //
    ∀ c, c ≠ rootCorner (Fin D) → ∀ x, |F c x| ≤ 1 }

def oneVertices (D : ℕ) (G : Type*) : BoundedVertices D G :=
  ⟨fun _ _ ↦ 1, fun _ _ _ ↦ by norm_num⟩

/-- The uniform multiset `stride * [1,length]` in the cyclic group. -/
def progressionMap (N length stride : ℕ) (a : Fin length) : ZMod N :=
  (stride : ZMod N) * ((a.val + 1 : ℕ) : ZMod N)

/-- A global dual of order `Dstar + 1`, with all directions equal. -/
def globalProgressionDual (N Dstar length stride : ℕ) [NeZero N]
    (F : Corner (Fin Dstar) → ZMod N → ℝ) : ZMod N → ℝ :=
  dualFunction (progressionMap N length stride)
    (fun _ : Fin Dstar ↦ progressionMap N length stride) F

/-- Integer coefficients are evaluated on the actual positive parameter box. -/
def polynomialValue {r M : ℕ} (P : MvPolynomial (Fin r) ℤ)
    (h : Fin r → Fin M) : ℤ :=
  MvPolynomial.eval (fun i ↦ ((h i).val : ℤ) + 1) P

/-- The parameterized multiset `P(h) * [-M,M]`, including multiplicities. -/
def polynomialDirection (N : ℕ) {r M : ℕ} (P : MvPolynomial (Fin r) ℤ)
    (h : Fin r → Fin M) (a : Fin (2 * M + 1)) : ZMod N :=
  (polynomialValue P h : ZMod N) * ((a.val : ℤ) - (M : ℤ) : ℤ)

/-- The averaged polynomial dual of order `D + 1`. Its inputs are fixed across h. -/
def polynomialAveragedDual (N r D M : ℕ) [NeZero N]
    (P : Fin (D + 1) → MvPolynomial (Fin r) ℤ)
    (F : Corner (Fin D) → ZMod N → ℝ) : ZMod N → ℝ :=
  averagedDualFunction (polynomialDirection N (M := M) (P 0))
    (fun h i ↦ polynomialDirection N (P i.succ) h) F

abbrev GlobalTest (N Dstar Q : ℕ) := Fin Q × BoundedVertices Dstar (ZMod N)

abbrev PolynomialTest (N D : ℕ) := BoundedVertices D (ZMod N)

abbrev TZTest (N Dstar D Q : ℕ) := GlobalTest N Dstar Q ⊕ PolynomialTest N D

def globalTestValue (N Dstar length Q : ℕ) [NeZero N]
    (t : GlobalTest N Dstar Q) : ZMod N → ℝ :=
  globalProgressionDual N Dstar length (t.1.val + 1) t.2.val

def polynomialTestValue (N r D M : ℕ) [NeZero N]
    (P : Fin (D + 1) → MvPolynomial (Fin r) ℤ)
    (t : PolynomialTest N D) : ZMod N → ℝ :=
  polynomialAveragedDual N r D M P t.val

def testValue (N r Dstar D M length Q : ℕ) [NeZero N]
    (P : Fin (D + 1) → MvPolynomial (Fin r) ℤ) :
    TZTest N Dstar D Q → ZMod N → ℝ :=
  Sum.elim (globalTestValue N Dstar length Q) (polynomialTestValue N r D M P)

theorem globalTestValue_abs_le_one (N Dstar length Q : ℕ) [NeZero N] [NeZero length]
    (t : GlobalTest N Dstar Q) (x : ZMod N) :
    |globalTestValue N Dstar length Q t x| ≤ 1 :=
  dualFunction_abs_le_one _ _ _ t.2.property x

theorem polynomialTestValue_abs_le_one (N r D M : ℕ) [NeZero N] [NeZero M]
    (P : Fin (D + 1) → MvPolynomial (Fin r) ℤ)
    (t : PolynomialTest N D) (x : ZMod N) :
    |polynomialTestValue N r D M P t x| ≤ 1 :=
  averagedDualFunction_abs_le_one _ _ _ t.property x

theorem testValue_abs_le_one (N r Dstar D M length Q : ℕ)
    [NeZero N] [NeZero M] [NeZero length]
    (P : Fin (D + 1) → MvPolynomial (Fin r) ℤ)
    (t : TZTest N Dstar D Q) (x : ZMod N) :
    |testValue N r Dstar D M length Q P t x| ≤ 1 := by
  cases t with
  | inl t => exact globalTestValue_abs_le_one _ _ _ _ t x
  | inr t => exact polynomialTestValue_abs_le_one _ _ _ _ P t x

theorem testValue_one (N r Dstar D M length Q : ℕ) [NeZero N] [NeZero M]
    (P : Fin (D + 1) → MvPolynomial (Fin r) ℤ) (x : ZMod N) :
    testValue N r Dstar D M length Q P (Sum.inr (oneVertices D (ZMod N))) x = 1 :=
  averagedDualFunction_one _ _ x

def globalFactors {A B : Type*} : List (A ⊕ B) → List A
  | [] => []
  | Sum.inl a :: l => a :: globalFactors l
  | Sum.inr _ :: l => globalFactors l

def polynomialFactors {A B : Type*} : List (A ⊕ B) → List B
  | [] => []
  | Sum.inl _ :: l => polynomialFactors l
  | Sum.inr b :: l => b :: polynomialFactors l

theorem split_factors_length {A B : Type*} (l : List (A ⊕ B)) :
    (globalFactors l).length + (polynomialFactors l).length = l.length := by
  induction l with
  | nil => rfl
  | cons t l ih => cases t <;> simp [globalFactors, polynomialFactors, ih, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm]

theorem productTest_split {A B X : Type*} (f : A → X → ℝ) (g : B → X → ℝ)
    (l : List (A ⊕ B)) (x : X) :
    productTest (Sum.elim f g) l x =
      productTest f (globalFactors l) x * productTest g (polynomialFactors l) x := by
  induction l with
  | nil => simp [productTest, globalFactors, polynomialFactors]
  | cons t l ih =>
    cases t <;>
      simp only [productTest, globalFactors, polynomialFactors, List.map_cons,
        List.prod_cons, Sum.elim_inl, Sum.elim_inr] at * <;> rw [ih] <;> ring

theorem uniform_sum_eq_average {G : Type*} [Fintype G] (f : G → ℝ) :
    (∑ x, uniformWeight G x * f x) = average f := by
  simp only [uniformWeight, average, ← Finset.mul_sum]
  ring

theorem residual_average_eq_difference {G : Type*} [Fintype G] (p g t : G → ℝ) :
    average (fun x ↦ (p x - g x) * t x) =
      (∑ x, uniformWeight G x * p x * t x) -
        ∑ x, uniformWeight G x * g x * t x := by
  rw [← uniform_sum_eq_average, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-- The finite-accuracy form of the literal two-family product estimate in TZ
Proposition 3.4. It is a theorem parameter, not a claim for arbitrary direction
families or arbitrary majorants. A source instantiation must check Section 3's
parameter regime and use its own majorant. -/
def TZ34ProductOrthogonality (N r Dstar D M length Q K : ℕ) [NeZero N]
    (P : Fin (D + 1) → MvPolynomial (Fin r) ℤ) (ν : ZMod N → ℝ) (τ : ℝ) : Prop :=
  ∀ (global : List (GlobalTest N Dstar Q)) (poly : List (PolynomialTest N D)),
    global.length + poly.length ≤ K →
    |average (fun x ↦ (ν x - 1) *
      productTest (globalTestValue N Dstar length Q) global x *
      productTest (polynomialTestValue N r D M P) poly x)| ≤ τ

theorem product_orthogonality_for_union (N r Dstar D M length Q K : ℕ) [NeZero N]
    (P : Fin (D + 1) → MvPolynomial (Fin r) ℤ) (ν : ZMod N → ℝ) (τ : ℝ)
    (hTZ34 : TZ34ProductOrthogonality N r Dstar D M length Q K P ν τ)
    (raw : List (TZTest N Dstar D Q)) (hlen : raw.length ≤ K) :
    |scalarCorrelation (uniformWeight (ZMod N)) ν
      (productTest (testValue N r Dstar D M length Q P) raw)| ≤ τ := by
  have hh := hTZ34 (globalFactors raw) (polynomialFactors raw)
    (by simpa only [split_factors_length] using hlen)
  have heq : scalarCorrelation (uniformWeight (ZMod N)) ν
      (productTest (testValue N r Dstar D M length Q P) raw) =
      average (fun x ↦ (ν x - 1) *
        productTest (globalTestValue N Dstar length Q) (globalFactors raw) x *
        productTest (polynomialTestValue N r D M P) (polynomialFactors raw) x) := by
    rw [← uniform_sum_eq_average]
    apply Finset.sum_congr rfl
    intro x hx
    rw [show testValue N r Dstar D M length Q P = Sum.elim
      (globalTestValue N Dstar length Q) (polynomialTestValue N r D M P) from rfl,
      productTest_split]
    ring
  rwa [heq]

/-- A single coherent cap-B model for both actual TZ dual families, including
the actual means. Product length and tolerance are chosen before N, all test
tuples, the nonnegative color functions, and their number of dual tests. -/
theorem exists_coherent_box_correlations
    {C : Type*} [Fintype C] (B mass ε : ℝ)
    (hB : 0 < B) (hmass : 0 ≤ mass) (hε : 0 < ε) :
    ∃ K : ℕ, ∃ τ : ℝ, 0 < τ ∧
      ∀ (N r Dstar D M length Q : ℕ) [NeZero N] [NeZero M] [NeZero length]
        (P : Fin (D + 1) → MvPolynomial (Fin r) ℤ)
        (ν : ZMod N → ℝ) (p : ZMod N × C → ℝ),
        (∀ x, 0 ≤ ν x) → average (fun x ↦ ν x + 1) ≤ mass →
        (∀ j, 0 ≤ p j) → (∀ x, ∑ c, p (x, c) ≤ B * ν x) →
        TZ34ProductOrthogonality N r Dstar D M length Q K P ν τ →
        ∃ g : ZMod N × C → ℝ,
          (∀ j, 0 ≤ g j) ∧ (∀ x, ∑ c, g (x, c) ≤ B) ∧
          (∀ c, |average (fun x ↦ p (x, c) - g (x, c))| ≤ ε) ∧
          (∀ c (t : GlobalTest N Dstar Q),
            |average (fun x ↦ (p (x, c) - g (x, c)) *
              globalTestValue N Dstar length Q t x)| ≤ ε) ∧
          (∀ c (t : PolynomialTest N D),
            |average (fun x ↦ (p (x, c) - g (x, c)) *
              polynomialTestValue N r D M P t x)| ≤ ε) := by
  classical
  obtain ⟨K, τ, hτ, hmodel⟩ := exists_bounded_model_accuracy (C := C) B mass ε hB hmass hε
  refine ⟨K, τ, hτ, ?_⟩
  intro N r Dstar D M length Q _ _ _ P ν p hν hmass' hp hmajor hTZ34
  obtain ⟨g, hg0, hgcap, hcorr⟩ := hmodel (uniformWeight (ZMod N)) ν
    (testValue N r Dstar D M length Q P) p
    (fun _ ↦ by exact uniformWeight_nonneg _) hν
    (by simpa only [uniform_sum_eq_average] using hmass')
    (testValue_abs_le_one N r Dstar D M length Q P) hp hmajor
    (product_orthogonality_for_union N r Dstar D M length Q K P ν τ hTZ34)
  have hc (c : C) (t : TZTest N Dstar D Q) :
      |average (fun x ↦ (p (x, c) - g (x, c)) *
        testValue N r Dstar D M length Q P t x)| ≤ ε := by
    rw [residual_average_eq_difference]
    exact hcorr c t
  refine ⟨g, hg0, hgcap, ?_, ?_, ?_⟩
  · intro c
    simpa only [testValue_one, mul_one] using hc c (Sum.inr (oneVertices D (ZMod N)))
  · intro c t
    exact hc c (Sum.inl t)
  · intro c t
    exact hc c (Sum.inr t)

/-- The actual coherent residual has the common majorant domination needed
at the root of the densification proof; its bound is independent of colors. -/
theorem coherent_residual_domination {X C : Type*} [Fintype C]
    (p g : X × C → ℝ) (ν : X → ℝ) (B : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hg : ∀ j, 0 ≤ g j)
    (hpcap : ∀ x, ∑ c, p (x, c) ≤ B * ν x)
    (hgcap : ∀ x, ∑ c, g (x, c) ≤ B) (x : X) (c : C) :
    |p (x, c) - g (x, c)| ≤ B * (ν x + 1) := by
  classical
  have hp' : p (x, c) ≤ B * ν x :=
    (Finset.single_le_sum (fun a _ ↦ hp (x, a)) (Finset.mem_univ c)).trans (hpcap x)
  have hg' : g (x, c) ≤ B :=
    (Finset.single_le_sum (fun a _ ↦ hg (x, a)) (Finset.mem_univ c)).trans (hgcap x)
  rw [abs_le]
  constructor <;> nlinarith [hp (x, c), hg (x, c)]

/-- Precisely the nonroot tuple condition in TZ Proposition 3.7. The choice
between `1` and `ν` is made once per vertex, not separately at each point. -/
def TZ37Admissible {G : Type*} (D : ℕ) (ν : G → ℝ)
    (F : Corner (Fin D) → G → ℝ) : Prop :=
  ∀ c, c ≠ rootCorner (Fin D) →
    (∀ x, |F c x| ≤ 1) ∨ (∀ x, |F c x| ≤ ν x)

/-- The polynomial conclusion of TZ 3.7 for a *specified residual*. Proving
this for the coherent residual constructed above remains a distinct task;
this definition does not assert it or quantify over arbitrary test families. -/
def TZ37PolynomialCorrelations (N r D M : ℕ) [NeZero N]
    (P : Fin (D + 1) → MvPolynomial (Fin r) ℤ) (ν h : ZMod N → ℝ) (ε : ℝ) : Prop :=
  ∀ F : Corner (Fin D) → ZMod N → ℝ, TZ37Admissible D ν F →
    |average (fun x ↦ h x * polynomialAveragedDual N r D M P F x)| ≤ ε

def TZ37GlobalCorrelations (N Dstar length Q : ℕ) [NeZero N]
    (ν h : ZMod N → ℝ) (ε : ℝ) : Prop :=
  ∀ (stride : Fin Q) (F : Corner (Fin Dstar) → ZMod N → ℝ),
    TZ37Admissible Dstar ν F →
    |average (fun x ↦ h x * globalProgressionDual N Dstar length (stride.val + 1) F x)| ≤ ε

/-- This is the actual averaged polynomial box power, not an opaque norm. -/
def polynomialBoxPower (N r D M : ℕ) [NeZero N]
    (P : Fin (D + 1) → MvPolynomial (Fin r) ℤ) (h : ZMod N → ℝ) : ℝ :=
  average (fun v : Fin r → Fin M ↦
    boxPower (uniformWeight (Fin (2 * M + 1))) (polynomialDirection N (P 0) v)
      (fun i : Fin D ↦ polynomialDirection N (P i.succ) v) h)

theorem polynomialBoxPower_nonneg (N r D M : ℕ) [NeZero N]
    (P : Fin (D + 1) → MvPolynomial (Fin r) ℤ) (h : ZMod N → ℝ) :
    0 ≤ polynomialBoxPower N r D M P h :=
  average_nonneg _ (fun _ ↦ boxPower_nonneg _ _ _ _)

/-- The exact self-dual identity needed after the concrete densification and
multilinear expansion in Corollary 3.9. It holds for unbounded residuals. -/
theorem polynomialBoxPower_eq_self_correlation (N r D M : ℕ) [NeZero N]
    (P : Fin (D + 1) → MvPolynomial (Fin r) ℤ) (h : ZMod N → ℝ) :
    polynomialBoxPower N r D M P h =
      average (fun x ↦ h x * polynomialAveragedDual N r D M P (fun _ ↦ h) x) :=
  (pairing_averagedDual_eq_average_boxPower _ _ h).symm

theorem polynomialBoxPower_le_of_self_correlation (N r D M : ℕ) [NeZero N]
    (P : Fin (D + 1) → MvPolynomial (Fin r) ℤ) (h : ZMod N → ℝ) (ε : ℝ)
    (hself : |average (fun x ↦ h x *
      polynomialAveragedDual N r D M P (fun _ ↦ h) x)| ≤ ε) :
    polynomialBoxPower N r D M P h ≤ ε := by
  rw [polynomialBoxPower_eq_self_correlation]
  exact (le_abs_self _).trans hself

theorem global_boxNorm_le_of_self_correlation (N Dstar length stride : ℕ) [NeZero N]
    (h : ZMod N → ℝ) (ε : ℝ)
    (hself : |average (fun x ↦ h x *
      globalProgressionDual N Dstar length stride (fun _ ↦ h) x)| ≤ ε) :
    boxNorm (progressionMap N length stride)
      (fun _ : Fin Dstar ↦ progressionMap N length stride) h ≤
        ε ^ (((2 : ℝ) ^ (Dstar + 1))⁻¹) := by
  have hpower : boxPower (uniformWeight (Fin length)) (progressionMap N length stride)
      (fun _ : Fin Dstar ↦ progressionMap N length stride) h ≤ ε := by
    rw [← pairing_dual_eq_boxPower]
    exact (le_abs_self _).trans hself
  unfold boxNorm
  simp only [Fintype.card_fin]
  exact Real.rpow_le_rpow (boxPower_nonneg _ _ _ _) hpower (by positivity)

theorem average_rpow_inv_le {H : Type*} [Fintype H] [Nonempty H]
    (f : H → ℝ) (hf : ∀ h, 0 ≤ f h) (p : ℝ) (hp : 1 ≤ p) :
    average (fun h ↦ f h ^ p⁻¹) ≤ (average f) ^ p⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hroot : 0 ≤ average (fun h ↦ f h ^ p⁻¹) :=
    average_nonneg _ (fun h ↦ Real.rpow_nonneg (hf h) _)
  apply (Real.le_rpow_inv_iff_of_pos hroot (average_nonneg f hf) hp0).mpr
  have hj := (convexOn_rpow hp).map_sum_le
    (t := Finset.univ) (w := uniformWeight H) (p := fun h ↦ f h ^ p⁻¹)
    (fun h _ ↦ uniformWeight_nonneg h) uniformWeight_sum
    (fun h _ ↦ Real.rpow_nonneg (hf h) _)
  have hid (h : H) : (f h ^ p⁻¹) ^ p = f h := by
    rw [← Real.rpow_mul (hf h), inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  simpa only [smul_eq_mul, hid, uniform_sum_eq_average] using hj

def polynomialBoxNormAverage (N r D M : ℕ) [NeZero N]
    (P : Fin (D + 1) → MvPolynomial (Fin r) ℤ) (h : ZMod N → ℝ) : ℝ :=
  average (fun v : Fin r → Fin M ↦
    boxNorm (polynomialDirection N (P 0) v)
      (fun i : Fin D ↦ polynomialDirection N (P i.succ) v) h)

/-- The averaged actual box norms are bounded by the corresponding power of
the actual averaged box powers; this is the final finite Holder/Jensen step. -/
theorem polynomialBoxNormAverage_le_power (N r D M : ℕ) [NeZero N] [NeZero M]
    (P : Fin (D + 1) → MvPolynomial (Fin r) ℤ) (h : ZMod N → ℝ) :
    polynomialBoxNormAverage N r D M P h ≤
      (polynomialBoxPower N r D M P h) ^ (((2 : ℝ) ^ (D + 1))⁻¹) := by
  unfold polynomialBoxNormAverage boxNorm polynomialBoxPower
  simp only [Fintype.card_fin]
  exact average_rpow_inv_le _ (fun _ ↦ boxPower_nonneg _ _ _ _) _
    (one_le_pow₀ (by norm_num))

/-- The required self-dual correlation implies small *actual averaged box
norms*. This theorem states that correlation as an explicit hypothesis; it
does not mistake bounded-test correlations for densification. -/
theorem polynomialBoxNormAverage_le_of_self_correlation
    (N r D M : ℕ) [NeZero N] [NeZero M]
    (P : Fin (D + 1) → MvPolynomial (Fin r) ℤ) (h : ZMod N → ℝ) (ε : ℝ)
    (hself : |average (fun x ↦ h x *
      polynomialAveragedDual N r D M P (fun _ ↦ h) x)| ≤ ε) :
    polynomialBoxNormAverage N r D M P h ≤ ε ^ (((2 : ℝ) ^ (D + 1))⁻¹) := by
  apply (polynomialBoxNormAverage_le_power N r D M P h).trans
  exact Real.rpow_le_rpow (polynomialBoxPower_nonneg N r D M P h)
    (polynomialBoxPower_le_of_self_correlation N r D M P h ε hself) (by positivity)

end

end PrimeLattice.CoherentBoxModels
