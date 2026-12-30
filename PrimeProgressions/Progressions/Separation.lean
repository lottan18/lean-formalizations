import Progressions.Averages
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The finite-dimensional separation step in Theorem D. We separate the
correlation vectors from the tolerance cube. Dividing by the ℓ¹ norm of the
functional places the resulting test in the absolutely convex hull. -/
open Finset
noncomputable section
namespace Progressions.Model

variable {ι : Type} [Fintype ι]

theorem normalize_separation (A : Set (ι → ℝ)) (ha : A.Nonempty)
    (hc : Convex ℝ A) (hk : IsCompact A) {ε : ℝ} (he : 0 < ε)
    (hb : ∀ v ∈ A, ∃ i, ε < |v i|) :
    ∃ c : ι → ℝ, (∑ i, |c i|) = 1 ∧ ∀ v ∈ A, ε < ∑ i, c i * v i := by
  classical
  let B := Set.Icc (fun _ : ι => -ε) (fun _ => ε)
  have hd : Disjoint B A := by
    apply Set.disjoint_left.mpr
    intro v hv hA
    obtain ⟨i,hi⟩ := hb v hA
    exact hi.not_ge (abs_le.mpr ⟨hv.1 i,hv.2 i⟩)
  obtain ⟨L,u,v,hu,huv,hv⟩ := geometric_hahn_banach_compact_closed
    (convex_Icc _ _) isCompact_Icc hc hk.isClosed hd
  let a (i : ι) := L (Pi.single i 1)
  have hr (w : ι → ℝ) : L w = ∑ i, a i * w i := by
    have heq : w = ∑ i, w i • (Pi.single i (1:ℝ) : ι → ℝ) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv => lhs; rw [heq]
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  let s := fun i => if 0 ≤ a i then ε else -ε
  have hs : s ∈ B := by
    constructor <;> intro i <;> simp only [s] <;> split <;> linarith
  have hmax : L s = ε * ∑ i, |a i| := by
    rw [hr,mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    dsimp [s]
    split
    · next h => rw [abs_of_nonneg h,mul_comm]
    · next h => rw [abs_of_neg (lt_of_not_ge h)];ring
  have hlt (w) (hw : w ∈ A) : ε * (∑ i, |a i|) < ∑ i, a i * w i := by
    rw [← hr,← hmax]
    exact (hu s hs).trans (huv.trans (hv w hw))
  have ht : 0 < ∑ i, |a i| := by
    by_contra! hn
    have hz (i : ι) : a i = 0 := abs_nonpos_iff.mp
      ((single_le_sum (f:=fun i => |a i|) (fun i _ => abs_nonneg _) (mem_univ i)).trans hn)
    obtain ⟨w,hw⟩ := ha
    simpa [hz] using hlt w hw
  refine ⟨fun i => a i / (∑ j, |a j|),?_,fun w hw => ?_⟩
  · simp only [abs_div,abs_of_pos ht,← sum_div,div_self ht.ne']
  · simp only [div_mul_eq_mul_div,← sum_div]
    exact (lt_div_iff₀ ht).mpr (hlt w hw)

end Progressions.Model
