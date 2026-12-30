import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Data.ZMod.Basic
import Progressions.Grid

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Progressions.PSZ

/-! A finitary correspondence principle on a countable group. Clopen
cylinders remember the density and every finite obstruction. -/

variable {G : Type} [AddCommGroup G] {k : ℕ}

def translate (g : G) (x : G → Bool) (a : G) : Bool := x (a + g)

theorem translate_cont (g : G) : Continuous (translate g) :=
  continuous_pi fun a => continuous_apply (a + g)

def atZero (G : Type) [Zero G] : Set (G → Bool) := {x | x 0 = true}

def cylinder (P : Fin k → G) : Set (G → Bool) := ⋂ j, translate (P j) ⁻¹' atZero G

theorem cylinder_iff {P : Fin k → G} {x : G → Bool} :
    x ∈ cylinder P ↔ ∀ j, x (P j) = true := by
  simp [cylinder,atZero,translate]

theorem clopen_atZero : IsClopen (atZero G) :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply 0)

theorem clopen_cylinder (P : Fin k → G) : IsClopen (cylinder P) := by
  have h j := (clopen_atZero (G:=G)).preimage (translate_cont (P j))
  exact ⟨isClosed_iInter fun j => (h j).isClosed,
         isOpen_iInter_of_finite fun j => (h j).isOpen⟩

def Invariant (μ : ProbabilityMeasure (G → Bool)) :=
  ∀ g : G, MeasurePreserving (translate g) (μ : Measure (G → Bool)) μ

variable [Countable G]

theorem invariant_limit {μ : ProbabilityMeasure (G → Bool)}
    {p : ℕ → ProbabilityMeasure (G → Bool)} (lim : Tendsto p atTop (𝓝 μ))
    (hp : ∀ n, Invariant (p n)) : Invariant μ := by
  intro g
  have h := (translate_cont g).measurable
  refine ⟨h, ?_⟩
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous p μ lim (translate_cont g)
  have same (n : ℕ) : (p n).map h.aemeasurable = p n :=
    ProbabilityMeasure.toMeasure_injective (hp n g).map_eq
  have h' : μ.map h.aemeasurable = μ := tendsto_nhds_unique hlim
    (lim.congr fun n => (same n).symm)
  exact congrArg ProbabilityMeasure.toMeasure h'

/-- An invariant system with no returns at any positive step is obtained
if there are invariant systems avoiding each finite initial range. -/
theorem no_returns_limit (P : ℕ → Fin k → G) (δ : ℝ)
    (avoid : ∀ T : ℕ, ∃ μ : ProbabilityMeasure (G → Bool), Invariant μ ∧
      δ ≤ (μ (atZero G) : ℝ) ∧ ∀ t : ℕ, 0 < t → t ≤ T → μ (cylinder (P t)) = 0) :
    ∃ μ : ProbabilityMeasure (G → Bool), Invariant μ ∧
      δ ≤ (μ (atZero G) : ℝ) ∧ ∀ t : ℕ, 0 < t → μ (cylinder (P t)) = 0 := by
  choose p inv density miss using avoid
  obtain ⟨μ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq p
  refine ⟨μ,invariant_limit hlim (fun i => inv (φ i)),?_,?_⟩
  · have ha := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hlim clopen_atZero
    exact ge_of_tendsto (NNReal.continuous_coe.continuousAt.tendsto.comp ha)
      (Eventually.of_forall fun i => density (φ i))
  · intro t ht
    have hb := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hlim (clopen_cylinder (P t))
    apply tendsto_nhds_unique hb
    apply tendsto_const_nhds.congr'
    filter_upwards [hφ.tendsto_atTop (eventually_ge_atTop t)] with i hi
    exact (miss (φ i) t ht hi).symm


open PrimeLattice

def lift {d D : ℕ} (c : Fin k → GridIndex d D) (t : ℕ) (j : Fin k) : GridIndex d D :=
  fun i l => c j i l * (t : ℤ) ^ (l.val+1)

/-- The law of the random translate of a finite pattern on a quotient of G.
The observation at the origin has exactly the counting density of the pattern. -/
theorem finite_law {A : Type} [AddCommGroup A] [Fintype A]
    (π : G →+ A) (f : A → Bool) :
    ∃ μ : ProbabilityMeasure (G → Bool), Invariant μ ∧
      (μ (atZero G) : ℝ) = (∑ x, if f x then (1 : ℝ) else 0) / Fintype.card A ∧
      ∀ P : Fin k → G, (∀ x, ¬ ∀ j, f (x + π (P j)) = true) → μ (cylinder P) = 0 := by
  classical
  let : MeasurableSpace A := ⊤
  let : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let F (x : A) (a : G) := f (x + π a)
  have hF := measurable_of_finite F
  let u := PMF.uniformOfFintype A
  let ν : ProbabilityMeasure A := ⟨u.toMeasure, inferInstance⟩
  let μ := ν.map hF.aemeasurable
  have law (S : Set (G → Bool)) (hS : MeasurableSet S) :
      (μ : Measure (G → Bool)) S =
        ∑ x : A, if F x ∈ S then (Fintype.card A : ℝ≥0∞)⁻¹ else 0 := by
    rw [show μ = ν.map hF.aemeasurable from rfl, ProbabilityMeasure.map_apply' _ _ hS]
    change u.toMeasure (F ⁻¹' S) = _
    rw [PMF.toMeasure_apply_fintype]
    simp [indicator, u, PMF.uniformOfFintype_apply]
  refine ⟨μ,?_,?_,?_⟩
  · intro g
    have hm := (translate_cont g).measurable
    refine ⟨hm, Measure.ext fun S hS => ?_⟩
    rw [Measure.map_apply hm hS, law _ (hm hS), law _ hS]
    have hmove (x : A) : translate g (F x) = F (x + π g) := by
      ext y
      simp only [translate,F,map_add,add_assoc,add_comm (π y) (π g)]
    simp only [mem_preimage,hmove]
    exact Equiv.sum_comp (Equiv.addRight (π g))
      (fun x => if F x ∈ S then (Fintype.card A : ℝ≥0∞)⁻¹ else 0)
  · change ((μ : Measure (G → Bool)) (atZero G)).toReal = _
    rw [law _ clopen_atZero.isOpen.measurableSet, ENNReal.toReal_sum, Finset.sum_div]
    · apply Finset.sum_congr rfl
      intro x _
      simp [F,atZero,apply_ite ENNReal.toReal,div_eq_mul_inv]
    · intro x _
      have hp : (Fintype.card A : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      split <;> simp [hp]
  · intro P hP
    have hnull (x : A) : F x ∉ cylinder P := fun hx => hP x ((cylinder_iff (P:=P) (x:=F x)).mp hx)
    rw [ProbabilityMeasure.coeFn_def]
    simp only [law _ (clopen_cylinder P).isOpen.measurableSet, if_neg (hnull _),
      Finset.sum_const_zero, ENNReal.toNNReal_zero]
end Progressions.PSZ

