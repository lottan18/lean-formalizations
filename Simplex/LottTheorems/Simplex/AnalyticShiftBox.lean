import LottTheorems.Simplex.AnalyticShift
import LottTheorems.Simplex.Orthogonality
import LottTheorems.Simplex.ResidueLift

/-! # The major-arc error on the lattice box

This specializes the translated version of (8.4) to lattice points,
integer numerators on simplex edges, and the full average over the shifts qh+s.
-/

namespace LottTheorems.Simplex
open Finset CircleMethod
open scoped Classical

/-- The archimedean quadratic phase in the distance coordinates of a simplex. -/
def simplexRealPhase {K d : ℕ} (θ : SimplexEdge K → ℝ) (z : Fin K → Fin d → ℝ) : ℝ :=
  edgePhase (fun e ↦ e.val.1) (fun e ↦ e.val.2) θ z

/-- The two phase factors for a rational major arc and the qh+s translation
of the real phase, in the counting normalization of the paper. -/
theorem majorArc_lattice_shift_error {K d q ℓ N : ℕ} [NeZero q] [NeZero ℓ]
    (hscale : q*ℓ ≤ N) (a : SimplexEdge K → ℤ) (θ : SimplexEdge K → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hθ : ∀ e, |θ e| ≤ M) (F : Fin K → Point d → ℂ) :
    let Z := Fin K → ↥(box d N)
    let T := Fin K → ((Fin d → Fin ℓ) × (Fin d → Fin q))
    let z (x : Z) (v : Fin K) (j : Fin d) : ℝ := ((x v).val j : ℤ)
    let t (u : T) (v : Fin K) (j : Fin d) : ℝ :=
      (q : ℝ) * ((u v).1 j).val + ((u v).2 j).val
    let w (x : Z) := stdExp (simplexRealPhase (fun e ↦ (a e : ℝ)/q) (z x))
    ‖(∑ x : Z, (w x * ∏ v, F v (x v).val) * stdExp (simplexRealPhase θ (z x))) -
      ∑ x : Z, (w x * ∏ v, F v (x v).val) *
        ((∑ u : T, stdExp (simplexRealPhase θ (fun v j ↦ z x v j + t u v j))) /
          (Fintype.card T : ℂ))‖ ≤
      (6*Real.pi*(Fintype.card (SimplexEdge K))*d*N*M*((q:ℝ)*ℓ)) *
        ∏ v, ∑ x : ↥(box d N), ‖F v x.val‖ := by
  dsimp only
  let T := Fin K → ((Fin d → Fin ℓ) × (Fin d → Fin q))
  let z (_v : Fin K) (x : ↥(box d N)) (j : Fin d) : ℝ := (x.val j : ℤ)
  let t (u : T) (v : Fin K) (j : Fin d) : ℝ := (q : ℝ)*((u v).1 j).val + ((u v).2 j).val
  have hz (v : Fin K) (x : ↥(box d N)) (j : Fin d) : 0 ≤ z v x j ∧ z v x j ≤ N := by
    obtain ⟨hlo,hhi⟩ := mem_box.mp x.property j
    exact ⟨by dsimp [z]; exact_mod_cast (by omega : (0 : ℤ) ≤ x.val j),
      by dsimp [z]; exact_mod_cast hhi⟩
  have ht (u : T) (v : Fin K) (j : Fin d) : 0 ≤ t u v j ∧ t u v j ≤ (q : ℝ)*ℓ := by
    constructor
    · dsimp [t]; positivity
    · have h := (combinedShift d ℓ q (u v) j).isLt
      rw [combinedShift_val, Nat.mul_comm ℓ q] at h
      dsimp [t]
      exact_mod_cast h.le
  simpa only [Fintype.card_fin, simplexRealPhase, z, t, T] using
    majorArc_translated_form_error (fun e : SimplexEdge K ↦ e.val.1) (fun e ↦ e.val.2)
      θ z t (fun v x ↦ F v x.val)
      (fun x ↦ stdExp (simplexRealPhase (fun e ↦ (a e : ℝ)/q) (fun v ↦ z v (x v))))
      (fun _ ↦ norm_stdExp _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by exact_mod_cast hscale) hM hz ht hθ

end LottTheorems.Simplex
