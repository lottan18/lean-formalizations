import SimplexDensity.LatticeGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
open scoped BigOperators Pointwise ENNReal
open Module MeasureTheory

namespace SimplexDensity.LatticeGeometry

theorem finite_lattice_packing {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype F]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {D : Set E} (hD : IsAddFundamentalDomain L D volume) (_hDfinite : volume D ≠ ⊤)
    (x : F → L) (hx : Function.Injective x) {A B : ℝ}
    (hA : ∀ i, ‖(x i : E)‖ ≤ A) (hB : ∀ y ∈ D, ‖y‖ ≤ B) :
    (Fintype.card F : ℝ) * ZLattice.covolume L ≤ volume.real (Metric.closedBall (0 : E) (A + B)) := by
  let : VAddInvariantMeasure L E volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup E volume)
  have hsub : (⋃ i, (x i) +ᵥ D) ⊆ Metric.closedBall (0 : E) (A + B) := by
    intro y hy
    obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans (add_le_add (hA i) (hB z hz))
  have hdisj : Pairwise (fun i j => AEDisjoint volume ((x i) +ᵥ D) ((x j) +ᵥ D)) :=
    fun i j hij => hD.aedisjoint (fun h => hij (hx h))
  have hmeasure : volume (⋃ i, (x i) +ᵥ D) = (Fintype.card F : ℝ≥0∞) * volume D := by
    rw [measure_iUnion₀ hdisj (fun i => hD.nullMeasurableSet_vadd (x i))]
    simp
  have hbound := measure_mono (μ := volume) hsub
  rw [hmeasure] at hbound
  have hreal := ENNReal.toReal_mono (isCompact_closedBall (0 : E) (A + B)).measure_lt_top.ne hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hD]
  exact hreal

theorem norm_le_of_mem_fundamentalDomain {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] (b : Basis ι ℝ E) {B : ℝ}
    (hb : ∀ i, ‖b i‖ ≤ B) {x : E} (hx : x ∈ ZSpan.fundamentalDomain b) :
    ‖x‖ ≤ (Fintype.card ι : ℝ) * B := by
  calc
    ‖x‖ = ‖∑ i, b.repr x i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ i, ‖b.repr x i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, B := by
      apply Finset.sum_le_sum
      intro i hi
      have hc := hx i
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1]
      exact (mul_le_mul_of_nonneg_right hc.2.le (norm_nonneg _)).trans (by simpa using hb i)
    _ = (Fintype.card ι : ℝ) * B := by simp

/-- Packing in a short fundamental domain of a full-rank sublattice controls
points of every containing lattice; the finite index cancels with covolume. -/
theorem finite_lattice_packing_of_sublattice {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype F]
    (L K : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology K] [IsZLattice ℝ K] (hLK : L ≤ K)
    {D : Set E} (hD : IsAddFundamentalDomain L D volume) (hDfinite : volume D ≠ ⊤)
    (x : F → K) (hx : Function.Injective x) {A B : ℝ}
    (hA : ∀ i, ‖(x i : E)‖ ≤ A) (hB : ∀ y ∈ D, ‖y‖ ≤ B) :
    (Fintype.card F : ℝ) * ZLattice.covolume K ≤
      volume.real (Metric.closedBall (0 : E) (2 * A + B)) := by
  classical
  let P : Submodule ℤ K := L.comap K.subtype
  let Q := K ⧸ P
  have hcard : Nat.card Q = L.toAddSubgroup.relIndex K.toAddSubgroup := rfl
  have hratio := ZLattice.covolume_div_covolume_eq_relIndex' L K hLK
  rw [← hcard] at hratio
  have hLpos := ZLattice.covolume_pos L volume
  have hKpos := ZLattice.covolume_pos K volume
  have hQpos : (0 : ℝ) < Nat.card Q := by rw [← hratio]; exact div_pos hLpos hKpos
  have hQnatpos : 0 < Nat.card Q := by exact_mod_cast hQpos
  let : Finite Q := Nat.finite_of_card_ne_zero (Nat.ne_of_gt hQnatpos)
  let : Fintype Q := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card] at hratio hQpos
  let f : F → Q := fun i => Submodule.Quotient.mk (x i)
  have hpart : ∀ q : Q,
      (Fintype.card {i : F // f i = q} : ℝ) * ZLattice.covolume L ≤
        volume.real (Metric.closedBall (0 : E) (2 * A + B)) := by
    intro q
    by_cases hempty : IsEmpty {i : F // f i = q}
    · simp [measureReal_nonneg]
    let a : {i : F // f i = q} := Classical.choice (not_isEmpty_iff.mp hempty)
    have hdiff : ∀ i : {i : F // f i = q}, (x i.val : E) - (x a.val : E) ∈ L := by
      intro i
      have hq : (Submodule.Quotient.mk (x i.val) : Q) = Submodule.Quotient.mk (x a.val) :=
        i.property.trans a.property.symm
      exact (Submodule.Quotient.eq P).mp hq
    let z : {i : F // f i = q} → L := fun i => ⟨(x i.val : E) - (x a.val : E), hdiff i⟩
    have hz : Function.Injective z := by
      intro i j h
      apply Subtype.ext
      apply hx
      apply Subtype.ext
      have hh := congrArg (fun v : L => (v : E) + (x a.val : E)) h
      simpa [z] using hh
    have hzbound : ∀ i, ‖(z i : E)‖ ≤ 2 * A := by
      intro i
      exact (norm_sub_le _ _).trans (by linarith [hA i.val, hA a.val])
    exact finite_lattice_packing L hD hDfinite z hz hzbound hB
  have hsumCard : (Fintype.card F : ℝ) = ∑ q : Q, (Fintype.card {i : F // f i = q} : ℝ) := by
    simpa using (Fintype.sum_fiberwise f (fun _ => (1 : ℝ))).symm
  have hsum : (Fintype.card F : ℝ) * ZLattice.covolume L ≤
      (Fintype.card Q : ℝ) * volume.real (Metric.closedBall (0 : E) (2 * A + B)) := by
    rw [hsumCard, Finset.sum_mul]
    calc
      ∑ q : Q, (Fintype.card {i : F // f i = q} : ℝ) * ZLattice.covolume L ≤
          ∑ _q : Q, volume.real (Metric.closedBall (0 : E) (2 * A + B)) :=
        Finset.sum_le_sum (fun q _ => hpart q)
      _ = (Fintype.card Q : ℝ) * volume.real (Metric.closedBall (0 : E) (2 * A + B)) := by simp
  have hdet := (div_eq_iff hKpos.ne').mp hratio
  rw [hdet, ← mul_assoc, mul_comm (Fintype.card F : ℝ) (Fintype.card Q : ℝ), mul_assoc] at hsum
  exact le_of_mul_le_mul_left hsum hQpos

end SimplexDensity.LatticeGeometry
