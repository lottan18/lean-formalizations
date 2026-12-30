import LottTheorems.Simplex.Geometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Appendix A. Averaging the number of points of a measurable set on translates
of a grid. The half-open cells partition [0,1)ᵈ exactly. -/
namespace LottTheorems.Simplex
noncomputable section
open Set MeasureTheory
open scoped BigOperators

abbrev RealPoint (d : ℕ) := Fin d → ℝ

def gridShift {d : ℕ} (N : ℕ) (x : Point d) : RealPoint d :=
  fun j => ((x j : ℝ)-1) / N

def gridCell (d N : ℕ) : Set (RealPoint d) := Set.pi univ (fun _ => Ico 0 (1 / (N:ℝ)))

def sample {d : ℕ} (N : ℕ) (E : Set (RealPoint d)) (u : RealPoint d) : Finset (Point d) := by
  classical exact (box d N).filter (fun x => gridShift N x + u ∈ E)

theorem grid_measurable (d N : ℕ) : MeasurableSet (gridCell d N) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico

theorem grid_ae (d N : ℕ) :
    gridCell d N =ᵐ[volume] Icc (0:RealPoint d) (fun _ => 1/(N:ℝ)) := by
  rw [volume_pi]
  exact Measure.univ_pi_Ico_ae_eq_Icc

theorem grid_index {d N : ℕ} (hN : 0 < N) {y : RealPoint d} {x : Point d} :
    y - gridShift N x ∈ gridCell d N ↔ ∀ j, ⌊y j * N⌋ = x j - 1 := by
  have hp : 0 < (N:ℝ) := by positivity
  simp only [gridCell,mem_pi,mem_univ,forall_const,Pi.sub_apply,gridShift,mem_Ico,
    Int.floor_eq_iff]
  push_cast
  apply forall_congr'
  intro j
  constructor
  · rintro ⟨hl,hu⟩
    field_simp at hl hu
    constructor <;> linarith
  · rintro ⟨hl,hu⟩
    constructor <;> field_simp <;> linarith

theorem grid_partition {d N : ℕ} (hN : 0 < N) (y : RealPoint d) :
    y ∈ Set.pi univ (fun _ => Ico (0:ℝ) 1) ↔
      ∃ x ∈ box d N, y - gridShift N x ∈ gridCell d N := by
  have hp : 0 < (N:ℝ) := by positivity
  constructor
  · intro hy
    refine ⟨fun j => ⌊y j*N⌋+1,mem_box.mpr ?_,(grid_index hN).mpr (by simp)⟩
    intro j
    obtain ⟨hl,hu⟩ := hy j (mem_univ j)
    have h₀ : 0 ≤ ⌊y j*N⌋ := Int.floor_nonneg.mpr (mul_nonneg hl hp.le)
    have h₁ : ⌊y j*N⌋ < (N:ℤ) := Int.floor_lt.mpr (by
      push_cast
      simpa using mul_lt_mul_of_pos_right hu hp)
    omega
  · rintro ⟨x,hx,hc⟩ j _
    have ht := Int.floor_eq_iff.mp ((grid_index hN).mp hc j)
    have hj := mem_box.mp hx j
    have ha : (1:ℝ) ≤ x j := by exact_mod_cast hj.1
    have hb : (x j:ℝ) ≤ N := by exact_mod_cast hj.2
    push_cast at ht
    exact ⟨nonneg_of_mul_nonneg_left (by linarith : 0 ≤ y j*N) hp,
      (mul_lt_mul_iff_left₀ hp).mp (by linarith)⟩

/-- The sampling identity in Appendix A. -/
theorem grid_identity {d N : ℕ} (hN : 0 < N) {E : Set (RealPoint d)}
    (hE : MeasurableSet E) (hcube : E ⊆ Icc (0:RealPoint d) 1) :
    IntegrableOn (fun u => ((sample N E u).card:ℝ)) (gridCell d N) volume ∧
    volume.real E = ∫ u in gridCell d N, ((sample N E u).card:ℝ) := by
  classical
  let W := gridCell d N
  let V (x : Point d) : Set (RealPoint d) := (fun y => gridShift N x + y) ⁻¹' E
  let T (x : Point d) : Set (RealPoint d) := E ∩ (fun y => y - gridShift N x) ⁻¹' W
  have hmW : MeasurableSet W := grid_measurable d N
  have hW : volume W ≠ ⊤ := by
    rw [show volume W = _ from measure_congr (grid_ae d N)]
    exact isCompact_Icc.measure_ne_top
  have hmV (x : Point d) : MeasurableSet (V x) := hE.preimage (measurable_const.add measurable_id)
  have hmT (x : Point d) : MeasurableSet (T x) :=
    hE.inter (hmW.preimage (measurable_id.sub measurable_const))
  have hcover : E =ᵐ[volume] ⋃ x ∈ box d N, T x := by
    have hu : Set.pi univ (fun _ : Fin d => Ico (0:ℝ) 1) =ᵐ[volume]
        Icc (0:RealPoint d) 1 := by
      rw [volume_pi]
      exact Measure.univ_pi_Ico_ae_eq_Icc
    filter_upwards [hu] with y hy
    apply propext
    change y ∈ E ↔ y ∈ ⋃ x ∈ box d N, T x
    simp only [mem_iUnion,T,mem_inter_iff,mem_preimage]
    constructor
    · intro he
      obtain ⟨x,hx,hcell⟩ := (grid_partition hN y).mp (Eq.mpr hy (hcube he))
      exact ⟨x,hx,he,hcell⟩
    · rintro ⟨x,hx,he,_⟩
      exact he
  have hd : PairwiseDisjoint (↑(box d N)) T := by
    intro x _ z _ hne
    apply disjoint_left.mpr
    intro y hy hz
    apply hne
    ext j
    have hx := (grid_index hN).mp hy.2 j
    have hz := (grid_index hN).mp hz.2 j
    omega
  have htranslate (x : Point d) : volume.real (T x) = volume.real (W ∩ V x) := by
    have ht : W ∩ V x = (fun y => gridShift N x + y) ⁻¹' T x := by
      ext y
      simp [T, V, and_comm]
    rw [ht]
    simp only [measureReal_def, measure_preimage_add]
  let f (x : Point d) := (V x).indicator (fun _ => (1:ℝ))
  have hfi (x : Point d) : IntegrableOn (f x) W volume :=
    (integrableOn_const hW).indicator (hmV x)
  have hf (u : RealPoint d) : (∑ x ∈ box d N, f x u) = ((sample N E u).card:ℝ) := by
    rw [sample, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : gridShift N x + u ∈ E <;> simp [f,V,hx]
  constructor
  · simp_rw [← hf]
    exact integrable_finsetSum _ fun x _ => hfi x
  calc
    volume.real E = ∑ x ∈ box d N, volume.real (T x) := by
      rw [measureReal_congr hcover]
      exact measureReal_biUnion_finset hd (fun x _ => hmT x) fun x _ =>
        ne_of_lt ((measure_mono (show T x ⊆ Icc (0:RealPoint d) 1 from
          inter_subset_left.trans hcube)).trans_lt isCompact_Icc.measure_lt_top)
    _ = ∫ u in W, ∑ x ∈ box d N, f x u := by
      rw [integral_finsetSum _ (fun x _ => hfi x)]
      apply Finset.sum_congr rfl
      intro x _
      rw [htranslate]
      dsimp [f]
      rw [setIntegral_indicator (hmV x), setIntegral_const]
      simp
    _ = _ := by simp_rw [hf]; rfl

theorem volume_le_of_grid_samples {d N : ℕ} (hN : 0 < N) {E : Set (RealPoint d)}
    (hE : MeasurableSet E) (hcube : E ⊆ Icc (0:RealPoint d) 1) (B : ℝ)
    (hB : ∀ u ∈ gridCell d N, ((sample N E u).card:ℝ) ≤ B) :
    volume.real E ≤ ((1:ℝ)/N)^d * B := by
  classical
  let W := gridCell d N
  have hmW : MeasurableSet W := grid_measurable d N
  have hW : volume W ≠ ⊤ := by
    rw [show volume W = _ from measure_congr (grid_ae d N)]
    exact isCompact_Icc.measure_ne_top
  have hv : volume.real W = ((1:ℝ)/N)^d := by
    rw [show volume.real W = _ from measureReal_congr (grid_ae d N)]
    change (volume (Icc (0:RealPoint d) (fun _ => 1/(N:ℝ)))).toReal = _
    rw [Real.volume_Icc_pi_toReal]
    · simp
    · intro j
      change 0 ≤ 1/(N:ℝ)
      positivity
  obtain ⟨hi,he⟩ := grid_identity hN hE hcube
  rw [he]
  exact (setIntegral_mono_on hi (integrableOn_const hW) hmW hB).trans_eq
    (by rw [setIntegral_const,hv,smul_eq_mul])

end
end LottTheorems.Simplex
