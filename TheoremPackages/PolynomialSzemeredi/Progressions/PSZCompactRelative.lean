import Progressions.PSZCompactScale
import Progressions.PSZColor
import Progressions.PSZCompactMeasure

/-!
# Recurrence of the good fibres

The colouring argument of Bergelson--Leibman §3.6 for two commuting
directions of an abelian action. We use the whole finite list of possible
witnesses and sum their masses. Consequently the fibre colourings need
neither measurable dependence on the base point nor a selection lemma.
-/

noncomputable section
open Filter Finset Polynomial MeasureTheory
open scoped Topology Classical
namespace Progressions.PSZ.Relative
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

private def dirs (P : ι → R[X]) (Q : κ → R[X]) (z : Option ι × κ) : Bool → R[X]
  | false => z.1.elim 0 P
  | true => Q z.2

/-- One finite list of offsets and positive dilations works for every
integer scale and every colouring, including one chosen in each fibre. -/
theorem pairedVdW (P : ι → R[X]) (Q : κ → R[X])
    (hP : ∀ i, (P i).eval 0 = 0) (hQ : ∀ j, (Q j).eval 0 = 0) (K : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (u : I → Window R) (m : I → ℕ), (∀ a, 0 < m a) ∧
    ∀ n : ℕ, ∀ F : R → R → Fin K, ∃ a : I, ∀ i j,
      F ((chart (u a) false).eval (n:R) + (P i).eval ((n*m a:ℕ):R))
        ((chart (u a) true).eval (n:R) + (Q j).eval ((n*m a:ℕ):R)) =
      F ((chart (u a) false).eval (n:R))
        ((chart (u a) true).eval (n:R) + (Q j).eval ((n*m a:ℕ):R)) := by
  have hz (z : Option ι × κ) (b : Bool) : (dirs P Q z b).eval 0 = 0 := by
    rcases z with ⟨_|i,j⟩ <;> cases b <;> simp [dirs,hP,hQ]
  let s := univ.image (fun z => pack (dirs P Q z))
  have hs : ∀ p ∈ s, p.eval 0 = 0 := by
    intro p hp
    obtain ⟨z,_,rfl⟩ := mem_image.mp hp
    exact pack_zero _ (hz z)
  obtain ⟨B,T,h⟩ := Color.vdW s hs (Fin K)
  refine ⟨↥B × ↥(T.filter (0 < ·)), inferInstance, fun a => a.1.val, fun a => a.2.val,
    fun a => (mem_filter.mp a.2.property).2,?_⟩
  intro n F
  let χ (u : Window R) :=
    F ((chart u false).eval (n:R)) ((chart u true).eval (n:R))
  obtain ⟨x,hx,t,ht,ht',hm⟩ := h χ
  have he (z : Option ι × κ) := hm (pack (dirs P Q z))
    (mem_image_of_mem _ (mem_univ z))
  dsimp only [χ] at he
  simp only [chart_pack _ (hz _)] at he
  refine ⟨(⟨x,hx⟩,⟨t,mem_filter.mpr ⟨ht,ht'⟩⟩),fun i j => ?_⟩
  simpa [dirs] using (he (some i,j)).trans (he (none,j)).symm

/-- Two commuting, jointly measure-preserving actions of the lattice.
The first slot is the compact direction, the second the mixing direction. -/
structure Action (R : Type) [CommRing R] {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) where
  move : R → R → Y → Y
  zero : ∀ y, move 0 0 y = y
  add : ∀ a b x z y, move (a+x) (b+z) y = move a b (move x z y)
  inv : ∀ a b, MeasurePreserving (move a b) ν ν

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

def returns (S : Action R ν) (B : Set Y) (P Q : ι → R[X]) (n : ℕ) : Set Y :=
  ⋂ i, S.move ((P i).eval (n:R)) ((Q i).eval (n:R)) ⁻¹' B

def SZ (S : Action R ν) : Prop :=
  ∀ B : Set Y, MeasurableSet B → 0 < ν.real B →
    ∀ (I : Type) [Fintype I] (P Q : I → R[X]),
      (∀ i, (P i).eval 0 = 0) → (∀ i, (Q i).eval 0 = 0) →
      Lower (fun n => ν.real (returns S B P Q n))

def good (S : Action R ν) (B : Set Y) (e : R → Y → ℝ)
    (P : ι → R[X]) (Q : κ → R[X]) (ε : ℝ) (n : ℕ) : Set Y :=
  { y | ∀ j, S.move 0 ((Q j).eval (n:R)) y ∈ B ∧
    ∀ i, e ((P i).eval (n:R)) (S.move 0 ((Q j).eval (n:R)) y) < ε }

theorem good_measurable (S : Action R ν) {B : Set Y} (hB : MeasurableSet B)
    {e : R → Y → ℝ} (he : ∀ r, Measurable (e r))
    (P : ι → R[X]) (Q : κ → R[X]) (ε : ℝ) (n : ℕ) :
    MeasurableSet (good S B e P Q ε n) := by
  simp only [good,Set.ofPred_forall,Set.ofPred_and]
  refine MeasurableSet.iInter fun j => MeasurableSet.inter ((S.inv _ _).measurable hB)
    (MeasurableSet.iInter fun i => ?_)
  exact measurableSet_lt ((he _).comp (S.inv _ _).measurable) measurable_const


/-- The diameter condition on each colour in a compact fibre. -/
def Cover (S : Action R ν) (e : R → Y → ℝ) (ε : ℝ) (K : ℕ) : Prop :=
  ∀ᵐ y ∂ν, ∃ χ : R → Fin K, ∀ x z, χ x = χ z → e (x-z) (S.move z 0 y) < ε

/-- The mean form of Bergelson--Leibman Lemma 3.6. The set of good
fibres includes all fibres satisfying the required inequalities. -/
theorem good_mean [Countable R] [IsFiniteMeasure ν] {S : Action R ν} (hS : SZ S)
    {B : Set Y} (hB : MeasurableSet B) (hb : 0 < ν.real B)
    {e : R → Y → ℝ} (he : ∀ r, Measurable (e r))
    (P : ι → R[X]) (Q : κ → R[X])
    (hP : ∀ i, (P i).eval 0 = 0) (hQ : ∀ j, (Q j).eval 0 = 0)
    {ε : ℝ} {K : ℕ} (hc : Cover S e ε K) :
    Lower (fun n => ν.real (good S B e P Q ε n)) := by
  obtain ⟨I,hI,u,m,hm,h⟩ := pairedVdW P Q hP hQ K
  let U (a : I × κ) := chart (u a.1) false
  let V (a : I × κ) := chart (u a.1) true + multiply (Q a.2) (m a.1)
  have hv (a : I × κ) : (V a).eval 0 = 0 := by
    unfold V
    rw [eval_add,chart_zero,multiply_zero (hQ a.2),add_zero]
  apply Lower.dilate (hS B hB hb _ U V (fun _ => chart_zero _ _) hv)
    (fun _ => measureReal_nonneg) m hm
  intro n
  let x a := (chart (u a) false).eval (n:R)
  let z a := (chart (u a) true).eval (n:R)
  let E a := S.move (x a) (z a) ⁻¹' good S B e P Q ε (n*m a)
  have hcov : ∀ᵐ y ∂ν, ∀ w : R, ∃ χ : R → Fin K, ∀ x z, χ x = χ z →
      e (x-z) (S.move z 0 (S.move 0 w y)) < ε :=
    ae_all_iff.mpr fun w => (S.inv 0 w).quasiMeasurePreserving.ae hc
  have hsub : returns S B U V n ≤ᵐ[ν] ⋃ a, E a := by
    filter_upwards [hcov] with y hy
    intro hbase
    choose χ hχ using hy
    obtain ⟨a,ha⟩ := h n (fun r w => χ w r)
    refine Set.mem_iUnion.mpr ⟨a,?_⟩
    intro j
    let q := (Q j).eval ((n*m a:ℕ):R)
    have eq : S.move 0 q (S.move (x a) (z a) y) = S.move (x a) (z a+q) y := by
      rw [← S.add,zero_add,add_comm q]
    change S.move 0 q (S.move (x a) (z a) y) ∈ B ∧
      ∀ i, e ((P i).eval ((n*m a:ℕ):R)) (S.move 0 q (S.move (x a) (z a) y)) < ε
    rw [eq]
    constructor
    · have ha' := Set.mem_iInter.mp hbase (a,j)
      simpa only [Set.mem_preimage,U,V,eval_add,eval_multiply] using ha'
    · intro i
      have hd := hχ (z a+q) (x a + (P i).eval ((n*m a:ℕ):R)) (x a) (ha i j)
      rwa [add_sub_cancel_left,← S.add,add_zero,zero_add] at hd
  refine (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hsub)).trans
    ((measureReal_iUnion_fintype_le E).trans (sum_le_sum fun a _ => ?_))
  exact le_of_eq ((S.inv (x a) (z a)).measureReal_preimage
    (good_measurable S hB he P Q ε _).nullMeasurableSet)

end Progressions.PSZ.Relative

