import Progressions.Combine
import Progressions.ScalarForms
import Progressions.TwinFormsBoundary

/-! Two scalar inputs and their applications. The generalized twin paper
uses the grouped shifts of §§5–6. A.1 alone does not cover those products. -/
open Filter
noncomputable section
namespace Progressions.Reference
open Progressions.Forms

def latticeScalar (d : ℕ) : Test d :=
  fun {_} [_] {_ _} [_] a W χ u b γ => ScalarUniform a (primeCoordinate χ W u b) γ

def twinScalar (T : Finset ℕ) : Test 1 :=
  fun {_} [_] {_ _} [_] a W χ u b γ => ∀ S,
    |Twins.TwinForms.scalar a T χ W u b S - 1| ≤ γ

theorem rectangles_of_scalar {d : ℕ} {w : ℝ} {T : Finset ℕ} {χ : ℝ → ℝ}
    (test : Test d)
    (h : ∀ {N : ℕ} [NeZero N] {A U : Type} [Fintype A] (a : A → U → Box d N)
      (W : ℕ) (u : ℝ) (b : Vec d) (γ : ℝ),
      test a W χ u b γ → Uniform a (majorant T χ W u b) γ)
    (hr : Rectangles d T w χ test) : Rectangles d T w χ (full d T) := by
  intro m s C t hm hs ht
  obtain ⟨p,hp,hp'⟩ := hr m s C t hm hs ht
  refine ⟨p,hp,?_⟩
  intro u hu hu'
  filter_upwards [hp' u hu hu'] with l hl
  intro γ hγ
  filter_upwards [hl γ hγ] with X hX
  intro inst b hb Q μ hQ hμ
  obtain ⟨hx,hy⟩ := hX b hb Q μ hQ hμ
  exact ⟨h _ _ _ _ _ hx,fun I _ _ hi => h _ _ _ _ _ (hy I hi)⟩

/-- Scalar specialization of Tao–Ziegler, arXiv:1603.07817,
Theorem A.1 for the normalized weight and ranges of this project. -/
def A1 (χ : ℝ → ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → Rectangles d {0} (1/10) χ (latticeScalar d)

def latticePET (χ : ℝ → ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ k : ℕ, ∀ P : Family d k,
    Vanishes P → generalPosition P → Function.Injective P → PETBound P {0} (1/10) χ

theorem lattice {χ : ℝ → ℝ} (hc : Cutoff χ) (hg : GridInput)
    (hK : KKL) (hA : A1 χ) (hp : latticePET χ) : latticeTheorem := by
  apply Repair.theorem_1 hg
  intro d hd k P hP hgen hinj
  exact combine hd hgen (by norm_num) (by norm_num) (by norm_num) hc hK
    (hp d hd k P hP hgen hinj)
    (rectangles_of_scalar (latticeScalar d)
      (fun _ _ _ _ _ => majorant_uniform_of_scalar) (hA d hd))

/-- Rectangular, cyclic version of Proposition 6.1 in arXiv:2505.17375,
for each subproduct of the fixed-dimensional systems. -/
def twinForms (χ : ℝ → ℝ) : Prop :=
  ∀ T : Finset ℕ, Twins.Admissible T → Rectangles 1 T 1 χ (twinScalar T)

def twinPET (χ : ℝ → ℝ) : Prop :=
  ∀ T : Finset ℕ, Twins.Admissible T → ∀ k : ℕ, ∀ P : Family 1 k,
    Vanishes P → Function.Injective P → PETBound P T 1 χ

theorem twins {χ : ℝ → ℝ} (hc : Cutoff χ) (hg : GridInput)
    (hK : KKL) (hA : twinForms χ) (hp : twinPET χ) : Twins.twinTheorem := by
  apply Twins.theorem_1 hg
  intro T ha ε he k P hP hinj
  have hgen : generalPosition P := by
    intro a b _ i i'
    rw [Subsingleton.elim i i']
  exact Repair.boxes zero_lt_one le_rfl
    (combine Nat.one_pos hgen zero_lt_one le_rfl he hc hK (hp T ha k P hP hinj)
      (rectangles_of_scalar (twinScalar T)
        (fun a _ _ _ _ => (Twins.TwinForms.uniform_iff a).mpr) (hA T ha)))

theorem fixed_shifts {χ : ℝ → ℝ} (hc : Cutoff χ) (hg : GridInput)
    (hK : KKL) (hA : twinForms χ) (hp : twinPET χ)
    {T : Finset ℕ} {m : ℕ} {ε : ℝ} (ha : Twins.Admissible T) (he : 0 < ε)
    (hcnt : Twins.Count T m ε) :
    ∃ S ⊆ T, S.card = m + 1 ∧ Twins.ShiftConclusion S :=
  Twins.corollary_1_1 hcnt (twins hc hg hK hA hp T m ε ha he hcnt)

theorem gap {χ : ℝ → ℝ} (hc : Cutoff χ) (hg : GridInput)
    (hK : KKL) (hA : twinForms χ) (hp : twinPET χ) (hcnt : Twins.PolymathInput) :
    Twins.GapConclusion :=
  Twins.corollary_1_2 hcnt (twins hc hg hK hA hp)

end Progressions.Reference
