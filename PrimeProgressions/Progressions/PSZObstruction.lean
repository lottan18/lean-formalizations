import Progressions.PSZMaximal
import Progressions.PSZCompactMeasure

open MeasureTheory Filter Polynomial PrimeLattice
open scoped NNReal
noncomputable section
namespace Progressions.PSZ
variable {d D k : ℕ}

def shiftSystem {G : Type} [CommRing G] {μ : ProbabilityMeasure (G → Bool)}
    (hi : Invariant μ) : System G (μ : Measure (G → Bool)) where
  move := translate
  zero x := by ext; simp [translate]
  add g h x := by ext; simp [translate,add_assoc]
  inv := hi

theorem factor_returns {μ : Process d D} (hi : Invariant μ)
    (hd : 0 < μ (atZero (Lattice d D))) (c : Fin k → Lattice d D)
    {b : MeasurableSpace (Lattice d D → Bool)}
    (hb : (shiftSystem hi).SZP (m:=MeasurableSpace.pi) b)
    (ha : MeasurableSet[b] (atZero (Lattice d D))) : Returns μ c := by
  let : MeasurableSpace (Lattice d D → Bool) := MeasurableSpace.pi
  have hp : 0 < (μ : Measure (Lattice d D → Bool)).real (atZero (Lattice d D)) :=
    NNReal.coe_pos.mpr hd
  obtain ⟨a,ha',K,hK⟩ := hb.2 _ ha hp _ (fun i => Mix.asPoly (c i))
    (fun i => (coeff_zero_eq_eval_zero _).symm.trans (Mix.asPoly_zero _))
  have he (n : ℕ) :
      (shiftSystem hi).hit (atZero (Lattice d D))
        (fun i => (Mix.asPoly (c i)).eval (n:Lattice d D)) = cylinder (lift c n) := by
    simp only [Mix.asPoly_eval]
    rfl
  have hx := hK K le_rfl
  simp_rw [he] at hx
  by_contra hn
  have hz (i : ℕ) (hi' : i ∈ Finset.Icc 1 K) :
      (μ : Measure (Lattice d D → Bool)).real (cylinder (lift c i)) = 0 := by
    have h0 : μ (cylinder (lift c i)) = 0 :=
      nonpos_iff_eq_zero.mp (le_of_not_gt (fun hp' => hn ⟨i,(Finset.mem_Icc.mp hi').1,hp'⟩))
    change (μ (cylinder (lift c i)) : ℝ) = 0
    simp [h0]
  rw [Finset.sum_eq_zero hz,zero_div] at hx
  exact ha'.not_ge hx

/-- A counterexample yields a stationary process whose maximal recurrent
factor misses the origin event even up to null sets. Both pure cases are
excluded. -/
theorem maximal_obstruction (c : Fin k → Lattice d D) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ m : ℕ, 0 < m → ¬ PolynomialGridRecurrence m ρ c) :
    ∃ μ : Process d D, ∃ hi : Invariant μ, 0 < μ (atZero (Lattice d D)) ∧
      ¬ CompactCoordinate μ ∧ ¬ Mix.WeakMix μ ∧ ¬ Returns μ c ∧
      ∃ b, Maximal (fun a => (shiftSystem hi).SZP (m:=MeasurableSpace.pi) a) b ∧
        ∀ B, MeasurableSet[b] B → ¬ (atZero (Lattice d D) =ᵐ[(μ : Measure _)] B) := by
  obtain ⟨μ,hi,hd,hx⟩ := missing_system c hρ h
  have hn : ¬ Returns μ c := by
    rintro ⟨t,ht,ha⟩
    exact ha.ne' (hx t ht)
  obtain ⟨b,hb⟩ := (shiftSystem hi).maximal_szp
  let : MeasurableSpace (Lattice d D → Bool) := MeasurableSpace.pi
  refine ⟨μ,hi,hd,fun h' => hn (compact_returns hi hd h' c),
    fun h' => hn (Mix.weak_returns hi hd h' c),hn,b,hb,?_⟩
  intro B hB he
  apply hn
  apply factor_returns hi hd c hb.1
  rw [← (shiftSystem hi).maximal_sat hb]
  exact ⟨clopen_atZero.isOpen.measurableSet,B,hB,he⟩

end Progressions.PSZ

