import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Lê–Lott, Sections 1–2. Commuting actions are encoded by an action of
the additive product group. This keeps composition identities explicit. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset MeasureTheory Filter
open scoped ENNReal
variable {F ι G H Ω : Type*} [Field F] [Fintype F] [AddCommGroup G]
  [AddCommGroup H] [MeasurableSpace Ω] {μ : Measure Ω}

def ball (F : Type*) [Field F] [Fintype F] (n : ℕ) : Finset F[X] :=
  letI := Fintype.ofEquiv (Fin n → F) (degreeLTEquiv F n).symm.toEquiv
  univ.map (Function.Embedding.subtype fun f => f ∈ degreeLT F n)

@[simp] theorem mem_ball {f : F[X]} {n : ℕ} : f ∈ ball F n ↔ f.degree < n := by
  rw [← mem_degreeLT]
  simp [ball]

@[simp] theorem card_ball (n : ℕ) : (ball F n).card = Fintype.card F ^ n := by
  let := Fintype.ofEquiv (Fin n → F) (degreeLTEquiv F n).symm.toEquiv
  rw [ball,card_map,card_univ]
  simpa using Fintype.card_congr (degreeLTEquiv F n).toEquiv

theorem ball_nonempty (F : Type*) [Field F] [Fintype F] (n : ℕ) : (ball F n).Nonempty :=
  ⟨0,mem_ball.mpr (by simp)⟩

structure Action (G : Type*) [AddCommGroup G] (μ : Measure Ω) where
  act : G → Ω → Ω
  zero : ∀ x, act 0 x = x
  add : ∀ a b x, act (a+b) x = act a (act b x)
  mp : ∀ a, MeasurePreserving (act a) μ μ

namespace Action

def pull (T : Action G μ) (L : H →+ G) : Action H μ where
  act a := T.act (L a)
  zero x := by rw [map_zero,T.zero]
  add a b x := by rw [map_add,T.add]
  mp _ := T.mp _

theorem commute (T : Action G μ) (a b : G) (x : Ω) :
    T.act a (T.act b x) = T.act b (T.act a x) := by rw [← T.add,add_comm,T.add]

theorem lintegral_act (T : Action G μ) (a : G) (g : Ω → ℝ≥0∞) :
    ∫⁻ x, g (T.act a x) ∂μ = ∫⁻ x, g x ∂μ := by
  let e : Ω ≃ᵐ Ω := {
    toFun := T.act a
    invFun := T.act (-a)
    left_inv := fun x => by rw [← T.add,neg_add_cancel,T.zero]
    right_inv := fun x => by rw [← T.add,add_neg_cancel,T.zero]
    measurable_toFun := (T.mp _).measurable
    measurable_invFun := (T.mp _).measurable }
  exact (T.mp a).lintegral_comp_emb e.measurableEmbedding g

/-- Averages along an arbitrary curve. -/
def average (T : Action G μ) (P : F[X] → G) (g : Ω → ℂ) (n : ℕ) (x : Ω) : ℂ :=
  (↑(Fintype.card F):ℂ)⁻¹ ^ n * ∑ f ∈ ball F n, g (T.act (P f) x)

theorem average_measurable (T : Action G μ) (P : F[X] → G)
    {g : Ω → ℂ} (hg : MemLp g 2 μ) (n : ℕ) : AEMeasurable (T.average P g n) μ := by
  unfold average
  exact aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun i _ =>
    (hg.comp_measurePreserving (T.mp _)).aemeasurable)

end Action

def evalCurve (P : ι → Polynomial F[X]) (f : F[X]) (i : ι) := (P i).eval f

def momentCurve (r : ι → ℕ) (f : F[X]) (i : ι) := f^(r i)

end FunctionFieldBourgain
