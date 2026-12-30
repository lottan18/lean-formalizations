import FunctionFieldBourgain.Downward

/-! The individual commuting actions of Theorems 1.2, 4.2 and 5.6,
with constants chosen before the space and the actions. -/
noncomputable section
universe v u
namespace FunctionFieldBourgain
open Polynomial Finset Function MeasureTheory Filter Topology
open scoped ENNReal
variable {F : Type u} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
  {ι H Ω : Type*} [AddCommGroup H] [MeasurableSpace Ω] {μ : Measure Ω}

def CommuteActions (T : ι → Action H μ) :=
  ∀ (i j : ι) (a b : H) (x : Ω), (T i).act a ((T j).act b x) = (T j).act b ((T i).act a x)

def compose (T : ι → Action H μ) (l : List ι) (a : ι → H) (x : Ω) :=
  l.foldr (fun i y => (T i).act (a i) y) x

theorem compose_comm {T : ι → Action H μ} (hc : CommuteActions T) (l : List ι)
    (a : ι → H) (j : ι) (b : H) (x : Ω) :
    (T j).act b (compose T l a x) = compose T l a ((T j).act b x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (T j).act b ((T i).act (a i) (compose T l a x)) = _
    rw [hc,ih]
    rfl

def actionOf {T : ι → Action H μ} (hc : CommuteActions T) (l : List ι) :
    Action (ι → H) μ where
  act := compose T l
  zero x := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change (T i).act 0 (compose T l 0 x) = x
      rw [(T i).zero,ih]
  add a b x := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change (T i).act (a i+b i) (compose T l (a+b) x) = _
      rw [(T i).add,ih,compose_comm hc]
      rfl
  mp a := by
    induction l with
    | nil => exact MeasurePreserving.id _
    | cons i l ih => exact ((T i).mp _).comp ih

def jointAverage {ℓ : ℕ} (P : Fin ℓ → Polynomial F[X]) (T : Fin ℓ → Action F[X] μ)
    (g : Ω → ℂ) (n : ℕ) (x : Ω) :=
  (Fintype.card F:ℂ)⁻¹^n * ∑ f ∈ ball F n,
    g (compose T (List.finRange ℓ) (fun i => (P i).eval f) x)

/-- The four conclusions in Theorem 1.2. Squared constants, including
the uniform oscillation bound and the maximal bound, come first. -/
def PaperTheorem {ℓ : ℕ} (P : Fin ℓ → Polynomial F[X]) : Prop :=
  ∃ C D : ℝ≥0∞, 0 < C ∧ C ≠ ∞ ∧ 0 < D ∧ D ≠ ∞ ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
      (T : Fin ℓ → Action F[X] μ), CommuteActions T →
      ∀ g : Ω → ℂ, MemLp g 2 μ → Conclusions μ g (jointAverage P T g) C D

theorem paper_of_discrete {ℓ : ℕ} (P : Fin ℓ → Polynomial F[X])
    (hd : DiscreteTheorem F p) : PaperTheorem.{v} P := by
  let r : exponents p (maxPower P) → ℕ := Subtype.val
  obtain ⟨C,hC,hC',hc⟩ := hd _ r Subtype.val_injective exponents_pos exponents_coprime
  refine ⟨C,4*(8*C+1),hC,hC',by positivity,by finiteness,?_⟩
  intro Ω _ μ _ T ht g hg
  let U := actionOf ht (List.finRange ℓ)
  apply conclusions_of_osc U (evalCurve P) hC' hg
  obtain ⟨S,hS⟩ := normal_form (p:=p) U P
  rw [hS g]
  have he : energy μ (g ∘ U.act (constantPart P)) = energy μ g :=
    U.lintegral_act (constantPart P) (fun x => ‖g x‖ₑ^2)
  rw [← he]
  exact transfer S _ exponents_pos hc (hg.comp_measurePreserving (U.mp _))

theorem discrete_printed (hl : LLW F p) (hg : GaussWithLinear F p) :
    DiscreteTheorem F p :=
  discrete_of_estimates (number_theory_of_C2 (epsilonfree43 (epsilonfree31 hl)) hg)

theorem theorem_1_2 {ℓ : ℕ} (P : Fin ℓ → Polynomial F[X]) (hl : LLW F p)
    (hg : GaussWithLinear F p) : PaperTheorem.{v} P :=
  paper_of_discrete P (discrete_printed hl hg)

theorem theorem_4_2 {k : ℕ} {r : Fin k → ℕ} (hi : StrictMono r)
    (hr : ∀ i, 0 < r i) (hp : ∀ i, p.Coprime (r i)) (T : Fin k → Action F[X] μ)
    (hc : CommuteActions T) {g : Ω → ℂ} (hg : MemLp g 2 μ)
    (hl : LLW F p) (ha : GaussWithLinear F p) :
    ∀ᵐ x ∂μ, ∃ a : ℂ, Tendsto (fun n =>
      (Fintype.card F:ℂ)⁻¹^n * ∑ f ∈ ball F n,
        g (compose T (List.finRange k) (fun i => f^(r i)) x)) atTop (𝓝 a) := by
  obtain ⟨C,_,hC,hd⟩ := discrete_printed hl ha _ r hi.injective hr hp
  let U := actionOf hc (List.finRange k)
  exact (conclusions_of_osc U _ hC hg (transfer U _ hr hd hg)).2.2.1


theorem theorem_5_6 {k : ℕ} (r : Fin k → ℕ) (hl : LLW F p) (ha : GaussWithLinear F p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ∞ ∧ ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω)
      [SigmaFinite μ] (T : Fin k → Action F[X] μ), CommuteActions T → ∀ g : Ω → ℂ,
      MemLp g 2 μ → OscBound μ (fun n x =>
        (Fintype.card F:ℂ)⁻¹^n * ∑ f ∈ ball F n,
          g (compose T (List.finRange k) (fun i => f^(r i)) x)) (C * energy μ g) := by
  let P (i) := (X : Polynomial F[X]) ^ r i
  obtain ⟨C,_,hc,hc',_,_,h⟩ := theorem_1_2.{v} P hl ha
  refine ⟨C,hc,hc',?_⟩
  intro Ω _ μ _ T ht g hg
  have he : jointAverage P T g = (fun n x =>
        (Fintype.card F:ℂ)⁻¹^n * ∑ f ∈ ball F n,
          g (compose T (List.finRange k) (fun i => f^(r i)) x)) := by
    funext n x
    simp [jointAverage,P]
  rw [← he]
  exact (h Ω μ T ht g hg).1

end FunctionFieldBourgain
