import Progressions.Grid
import Progressions.Lift

/-!
# Dense periodic sets from a failure of finite polynomial recurrence

The ambient group is a power of a cyclic group. Place a grid of side 2B
in the middle half of the torus of side 4B, where B exceeds the size of
every displacement at the first T steps. A torus pattern in this range
then lifts to an integral pattern, even when none of the maps is zero.
-/

open Finset PrimeLattice
namespace Progressions.PSZ

variable {d D k B : ℕ}

private def middle (v : DigitGrid d D (2*B)) : Fin d → Fin D → ZMod (4*B) :=
  fun i l => (((v i l).val + B : ℕ) : ZMod (4*B))

private theorem middle_val (v : DigitGrid d D (2*B)) (i : Fin d) (l : Fin D) :
    (middle v i l).val = (v i l).val + B := by
  apply ZMod.val_natCast_of_lt
  have := (v i l).isLt
  omega

private theorem middle_injective :
    Function.Injective (middle (d:=d) (D:=D) (B:=B)) := by
  intro u v h
  funext i l
  apply Fin.ext
  have e := congrArg (fun w : Fin d → Fin D → ZMod (4*B) => (w i l).val) h
  simp only [middle_val] at e
  exact Nat.add_right_cancel e

private theorem middle_card (d D B : ℕ) [NeZero (4*B)] :
    Fintype.card (Fin d → Fin D → ZMod (4*B)) =
      Fintype.card (DigitGrid d D (2*B)) * 2^(d*D) := by
  simp only [DigitGrid,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  rw [← pow_mul,← pow_mul, Nat.mul_comm D d, ← mul_pow]
  congr 1
  omega

private theorem bounded_shifts (c : Fin k → GridIndex d D) (T : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ (t : ℕ), t ≤ T → ∀ j i l,
      |c j i l * (t : ℤ)^((l : Fin D).val+1)| < (B:ℤ) := by
  let a : Fin (T+1) × Fin k × Fin d × Fin D → ℕ :=
    fun ⟨t,j,i,l⟩ => (c j i l * (t.val : ℤ)^(l.val+1)).natAbs
  refine ⟨univ.sup a + 1, Nat.succ_pos _, ?_⟩
  intro t ht j i l
  have h := le_sup (f:=a) (mem_univ (⟨t, Nat.lt_succ_of_le ht⟩,j,i,l))
  change (c j i l * (t : ℤ)^(l.val+1)).natAbs ≤ univ.sup a at h
  rw [← Int.natCast_natAbs]
  omega

/-- The finite obstruction needed for the correspondence principle. The
density loss is fixed independently of the length T of the forbidden list. -/
theorem torus_counterexamples (c : Fin k → GridIndex d D) {ρ : ℝ} (_hρ : 0 < ρ)
    (h : ∀ m : ℕ, 0 < m → ¬ PolynomialGridRecurrence m ρ c) (T : ℕ) :
    ∃ (m : ℕ) (_ : NeZero m) (f : (Fin d → Fin D → ZMod m) → Bool),
      ρ / 2^(d*D) ≤ (∑ x, if f x then (1 : ℝ) else 0) /
        Fintype.card (Fin d → Fin D → ZMod m) ∧
      ∀ x, ∀ t : ℕ, 0 < t → t ≤ T →
        ¬ ∀ j : Fin k, f (x + fun i l => ((c j i l * (t:ℤ)^(l.val+1) : ℤ) : ZMod m)) = true := by
  classical
  obtain ⟨B,hB,hbound⟩ := bounded_shifts c T
  let : NeZero (4*B) := ⟨by omega⟩
  have hh := h (2*B) (by omega)
  unfold PolynomialGridRecurrence at hh
  rw [not_forall] at hh
  obtain ⟨E,hE⟩ := hh
  obtain ⟨hd,hno⟩ := Classical.not_imp.mp hE
  let A := E.image middle
  refine ⟨4*B,inferInstance,fun x => decide (x ∈ A),?_,?_⟩
  · have hcard : 0 < (Fintype.card (Fin d → Fin D → ZMod (4*B)) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    rw [div_le_div_iff₀ (by positivity) hcard]
    have hs : (∑ x, if decide (x ∈ A) then (1:ℝ) else 0) = (E.card : ℝ) := by
      have hA : A.card = E.card := card_image_of_injective _ middle_injective
      simp [hA]
    rw [hs,middle_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  · intro x t ht htT hall
    apply hno
    refine ⟨(fun i l => ((x i l).val : ℤ) - B),t,ht,?_⟩
    intro j
    have hj := of_decide_eq_true (hall j)
    obtain ⟨v,hv,he⟩ := mem_image.mp hj
    refine ⟨v,hv,?_⟩
    funext i l
    have he' := congrFun (congrFun he i) l
    rw [Pi.add_apply, Pi.add_apply] at he'
    let u := c j i l * (t:ℤ)^(l.val+1)
    have heq : (x i l + (u : ZMod (4*B))).val = (v i l).val + B :=
      (congrArg ZMod.val he'.symm).trans (middle_val v i l)
    have hvlt := (v i l).isLt
    have hu := (unwrap (x i l) u (hbound t htT j i l) (by rw [heq]; omega)).2
    rw [heq] at hu
    change ((v i l).val : ℤ) = (x i l).val - (B:ℤ) + u
    omega

end Progressions.PSZ
