import LottTheorems.Simplex.MajorLiftMove

/-! The normalized smoothed major form and the shift formulation of Lemma 8.1. -/
namespace LottTheorems.Simplex
open Finset UnitAddTorus CircleMethod
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000

def majorForm {K d q : ℕ} [NeZero q] (N ℓ : ℕ) (a : SimplexEdge K → ZMod q)
    (θ : SimplexEdge K → ℝ) (F : Fin K → Point d → ℝ) : ℂ :=
  majorRaw a (fun e => (θ e : UnitAddCircle)) (fun i => majorInput N q ℓ (F i)) /
    ((q:ℂ)^d)^K

def majorLiftPhase {K d N q : ℕ} (a : SimplexEdge K → ZMod q)
    (θ : SimplexEdge K → ℝ) (x : Fin K → MajorRecord d (2*N) q) : ℂ :=
  mFourier (edgeDistance (fun i => (x i).1.val)) (fun e => (θ e : UnitAddCircle)) *
    stdExp (simplexPhase (majorFraction a) (fun i => majorRep (x i).2))

theorem majorForm_expand {K d q : ℕ} [NeZero q] (N ℓ : ℕ) (a : SimplexEdge K → ZMod q)
    (θ : SimplexEdge K → ℝ) (F : Fin K → Point d → ℝ) :
    majorForm N ℓ a θ F =
      (∑ x : Fin K → MajorRecord d (2*N) q, ∑ h : Fin K → Fin d → Fin ℓ,
        majorLiftPhase a θ x *
          ∏ i, (majorZero N (F i) (majorSource q (majorBase (x i)) (h i)):ℂ)) /
          (Fintype.card (Fin K → MajorShift d ℓ q) : ℂ) := by
  have he : (Fintype.card (Fin K → MajorShift d ℓ q) : ℂ) = ((ℓ:ℂ)^d)^K * ((q:ℂ)^d)^K := by
    simp [MajorShift,mul_pow]
  rw [he, ← div_div, majorForm]
  congr 1
  rw [majorRaw, Finset.sum_div]
  apply sum_congr rfl
  intro x _
  simp only [majorInput, majorSmooth, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_natCast,Finset.prod_div_distrib,Finset.prod_const, Finset.card_univ,Fintype.card_fin,
    Fintype.prod_sum, ← Finset.mul_sum, mul_div_assoc, majorLiftPhase]

theorem majorForm_shift {K d q N ℓ : ℕ} [NeZero q] (hs : q*ℓ ≤ N)
    (a : SimplexEdge K → ZMod q) (θ : SimplexEdge K → ℝ) (F : Fin K → Point d → ℝ) :
    let Z := Fin K → ↥(box d N)
    let T := Fin K → MajorShift d ℓ q
    let z (x : Z) (v : Fin K) (j : Fin d) : ℝ := ((x v).val j : ℤ)
    let t (u : T) (v : Fin K) (j : Fin d) : ℝ :=
      (q : ℝ) * ((u v).1 j).val + ((u v).2 j).val
    majorForm N ℓ a θ F = ∑ x : Z,
      (stdExp (simplexRealPhase (majorFraction a) (z x)) * ∏ v, (F v (x v).val:ℂ)) *
        ((∑ u : T, stdExp (simplexRealPhase θ (fun v j ↦ z x v j + t u v j))) /
          (Fintype.card T : ℂ)) := by
  dsimp only
  rw [majorForm_expand, majorMoveAll_sum hs, Finset.sum_div]
  apply sum_congr rfl
  intro x _
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro u _
  have hu (v : Fin K) (j : Fin d) :
      ((majorMove hs (x v) (u v)).1.val j : ℝ) =
        ((x v).val j:ℝ) + ((q:ℝ)*((u v).1 j).val + ((u v).2 j).val) := by
    change (((x v).val j + (q:ℤ)*((u v).1 j:ℤ) + ((u v).2 j:ℤ) : ℤ):ℝ) = _
    push_cast
    ring
  simp only [majorLiftPhase,mFourier_simplexPhase,majorMove_residue,major_mod_phase_residue]
  simp only [simplexPhase,simplexRealPhase,edgePhase,edgeDistance,sqDist,Int.cast_sum,Int.cast_pow,
    Int.cast_sub,hu]
  ring

/-- Lemma 8.1 on the actual input box. The cutoff is built into majorSmooth. -/
theorem majorForm_approx {K d q N ℓ : ℕ} [NeZero q] [NeZero ℓ] (hs : q*ℓ ≤ N)
    (a : SimplexEdge K → ZMod q) (θ : SimplexEdge K → ℝ) (F : Fin K → Point d → ℝ) :
    ‖configurationFourierSum N F ((fun i => (θ i : UnitAddCircle)) + rationalCenter a) -
      majorForm N ℓ a θ F‖ ≤
      (6*Real.pi*Fintype.card (SimplexEdge K)*d*N*‖θ‖*((q:ℝ)*ℓ)) *
        ∏ v, ∑ x ∈ box d N, |F v x| := by
  have h := majorArc_lattice_shift_error hs (fun e => ((a e).val:ℤ)) θ (norm_nonneg θ)
    (fun e => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm θ e)
    (fun i x => (F i x:ℂ))
  dsimp only at h
  have hc : ((fun i => (θ i : UnitAddCircle)) + rationalCenter a) =
      (fun i => ((θ i + majorFraction a i : ℝ) : UnitAddCircle)) := by
    funext i
    simp only [Pi.add_apply,rationalCenter,majorFraction, AddCircle.coe_add]
  rw [majorForm_shift hs,hc,configurationFourierSum_eq_sum_box]
  simp only [Int.cast_natCast,Complex.norm_real,Real.norm_eq_abs] at h
  refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
  · congr 2
    apply sum_congr rfl
    intro x _
    rw [mFourier_simplexPhase]
    simp only [simplexPhase,add_mul,Finset.sum_add_distrib,stdExp_add,simplexRealPhase,edgePhase,
      edgeDistance,sqDist,Int.cast_sum,Int.cast_pow,Int.cast_sub,majorFraction]
    ring
  · congr 1
    exact prod_congr rfl fun v _ => Finset.sum_coe_sort _ (fun x => |F v x|)

end
end LottTheorems.Simplex
