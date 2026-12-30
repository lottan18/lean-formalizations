import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Variation of the major-arc quadratic phase

Lott, Magyar and Ponagandla, arXiv:2609.13126v4, Lemma 8.1.
The edge and coordinate sums are finite. The estimates apply to lattice
configurations by casting their coordinates to the reals.
-/

namespace LottTheorems.Simplex

open Finset CircleMethod

/-- The real phase of the system of squared edge lengths. -/
def edgePhase {V E I : Type*} [Fintype E] [Fintype I] (left right : E → V)
    (θ : E → ℝ) (z : V → I → ℝ) : ℝ :=
  ∑ e, θ e * ∑ j, (z (left e) j - z (right e) j)^2

private theorem coord_square_shift {a b N B : ℝ}
    (ha : |a| ≤ N) (hb : |b| ≤ B) (hBN : B ≤ N) :
    |(a+b)^2-a^2| ≤ 3*N*B := by
  rw [show (a+b)^2-a^2 = b*(2*a+b) by ring, abs_mul]
  have hsum : |2*a+b| ≤ 3*N := calc
    _ ≤ |2*a| + |b| := abs_add_le _ _
    _ ≤ 3*N := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  calc
    _ ≤ B*(3*N) := mul_le_mul hb hsum (abs_nonneg _) ((abs_nonneg _).trans hb)
    _ = _ := by ring

/-- A perturbation by a shift in [0,B] changes the exponential phase by at most
6π times the number of edges and coordinates times N B max|θ|. -/
theorem norm_edgePhase_shift_le {V E I : Type*} [Fintype E] [Fintype I]
    (left right : E → V) (θ : E → ℝ) (z t : V → I → ℝ) {N B M : ℝ}
    (hB : 0 ≤ B) (hBN : B ≤ N) (hM : 0 ≤ M)
    (hz : ∀ v j, 0 ≤ z v j ∧ z v j ≤ N) (ht : ∀ v j, 0 ≤ t v j ∧ t v j ≤ B)
    (hθ : ∀ e, |θ e| ≤ M) :
    ‖stdExp (edgePhase left right θ (fun v j ↦ z v j+t v j)) - stdExp (edgePhase left right θ z)‖ ≤
      6*Real.pi*(Fintype.card E)*(Fintype.card I)*N*M*B := by
  let A := 3*N*B
  have hcoord (e : E) (j : I) :
      |((z (left e) j+t (left e) j) - (z (right e) j+t (right e) j))^2 -
        (z (left e) j-z (right e) j)^2| ≤ A := by
    rw [show z (left e) j+t (left e) j - (z (right e) j+t (right e) j) =
      (z (left e) j-z (right e) j)+(t (left e) j-t (right e) j) by ring]
    exact coord_square_shift (abs_le.mpr ⟨by linarith [(hz (left e) j).1, (hz (right e) j).2],
      by linarith [(hz (left e) j).2, (hz (right e) j).1]⟩)
      (abs_le.mpr ⟨by linarith [(ht (left e) j).1, (ht (right e) j).2],
      by linarith [(ht (left e) j).2, (ht (right e) j).1]⟩) hBN
  have hsum (e : E) : |(∑ j, ((z (left e) j+t (left e) j) -
      (z (right e) j+t (right e) j))^2) - ∑ j, (z (left e) j-z (right e) j)^2| ≤
      (Fintype.card I : ℝ)*A := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : I, A := sum_le_sum fun j _ ↦ hcoord e j
      _ = _ := by simp
  refine (norm_stdExp_sub_stdExp_le _ _).trans ?_
  unfold edgePhase
  rw [← sum_sub_distrib]
  have he (e : E) : |θ e * ∑ j, ((z (left e) j+t (left e) j) -
      (z (right e) j+t (right e) j))^2 - θ e * ∑ j, (z (left e) j-z (right e) j)^2| ≤
      M * ((Fintype.card I : ℝ)*A) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (hθ e) (hsum e) (abs_nonneg _) hM
  calc
    _ ≤ (2*Real.pi)*(∑ _e : E, M*((Fintype.card I : ℝ)*A)) :=
      mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦ he e))
        (by positivity)
    _ = _ := by simp [A]; ring

/-- Comparing a finite linear form with its averaged translates. This is the
averaging and summation step after the phase estimate in (8.4). -/
theorem norm_sum_sub_shift_average_le {Z T : Type*} [Fintype Z] [Fintype T] [Nonempty T]
    (w p : Z → ℂ) (p' : Z → T → ℂ) {B : ℝ}
    (h : ∀ z t, ‖p z - p' z t‖ ≤ B) :
    ‖(∑ z, w z * p z) - ∑ z, w z * ((∑ t, p' z t) / (Fintype.card T : ℂ))‖ ≤
      B * ∑ z, ‖w z‖ := by
  have hT : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have hTC : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hz (z : Z) :
      ‖p z - (∑ t, p' z t)/(Fintype.card T : ℂ)‖ ≤ B := by
    have hidentity : p z - (∑ t, p' z t)/(Fintype.card T : ℂ) =
        (∑ t, (p z - p' z t))/(Fintype.card T : ℂ) := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      field_simp
    rw [hidentity, norm_div, Complex.norm_natCast, div_le_iff₀ hT]
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ _t : T, B := sum_le_sum fun t _ ↦ h z t
      _ = _ := by simp [mul_comm]
  rw [← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)
  rw [← mul_sub, norm_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hz z) (norm_nonneg _)


/-- The major-arc smoothing error (8.4), in the translated form obtained after
expanding the convolutions in (8.1). Each vertex may have its own finite
support. The weight w is the complete rational phase. -/
theorem majorArc_translated_form_error {V E I T : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype I] [Fintype T] [Nonempty T]
    {X : V → Type*} [∀ v, Fintype (X v)] (left right : E → V)
    (θ : E → ℝ) (z : ∀ v, X v → I → ℝ) (t : T → V → I → ℝ)
    (F : ∀ v, X v → ℂ) (w : (∀ v, X v) → ℂ) (hw : ∀ x, ‖w x‖ = 1)
    {N B M : ℝ} (hB : 0 ≤ B) (hBN : B ≤ N) (hM : 0 ≤ M)
    (hz : ∀ v x j, 0 ≤ z v x j ∧ z v x j ≤ N)
    (ht : ∀ u v j, 0 ≤ t u v j ∧ t u v j ≤ B) (hθ : ∀ e, |θ e| ≤ M) :
    ‖(∑ x : ∀ v, X v, (w x * ∏ v, F v (x v)) *
        stdExp (edgePhase left right θ (fun v ↦ z v (x v)))) -
      ∑ x : ∀ v, X v, (w x * ∏ v, F v (x v)) *
        ((∑ u : T, stdExp (edgePhase left right θ (fun v j ↦ z v (x v) j+t u v j))) /
          (Fintype.card T : ℂ))‖ ≤
      (6*Real.pi*(Fintype.card E)*(Fintype.card I)*N*M*B) *
        ∏ v, ∑ y : X v, ‖F v y‖ := by
  classical
  have h := norm_sum_sub_shift_average_le (fun x : ∀ v, X v ↦ w x * ∏ v, F v (x v))
    (fun x ↦ stdExp (edgePhase left right θ (fun v ↦ z v (x v))))
    (fun x u ↦ stdExp (edgePhase left right θ (fun v j ↦ z v (x v) j+t u v j)))
    (fun x u ↦ (norm_sub_rev _ _).trans_le (norm_edgePhase_shift_le left right θ
      (fun v ↦ z v (x v)) (t u) hB hBN hM (fun v j ↦ hz v (x v) j) (ht u) hθ))
  simpa only [norm_mul, hw, one_mul, norm_prod, Fintype.prod_sum] using h

end LottTheorems.Simplex
