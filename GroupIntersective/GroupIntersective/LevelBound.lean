import GroupIntersective.LevelLift

/-! The two alternatives leading to (12.4). The analytic input here
is exactly the arithmetic level inequality cited as Theorem A. -/
noncomputable section
open Real Finset
namespace GroupIntersective.Sparse

variable {t d : ℕ} {D B X : ℝ} {A : Finset ℤ}

def energy (A : Finset ℤ) (ξ : ℝ) (P : Finset (ℕ × ℕ)) :=
  ∑ p ∈ P, ‖indicatorHat A (point p + ξ)‖^2

theorem equation_12_4 (GS : Theorem_A) {P : Finset (ℕ × ℕ)}
    (h : ∀ p ∈ P, InClass D B t d p)
    (ξ : ℝ) (hA : A ⊆ box X) (ht : t ≠ 0) (hx : 0 < X)
    (hr : (firstModulus t B:ℝ) ≤ X)
    (ha : 0 < density A X) (ha' : density A X < 1/2)
    (hd : 1 ≤ d) (hd' : (d:ℝ) ≤ loss (density A X) / 128)
    (hsize : ∀ b : ZMod (firstModulus t B), let n : ℝ := length X b
        1 ≤ n ∧ 2*n^(-(1:ℝ)/2) < density A X ∧
        D^2 ≤ n^(1/(32 * loss (density A X)))) :
    let α := density A X
    energy A ξ P ≤ 2 * α^2 * X^2 * (2^13 * loss α/d)^d ∨
      ∃ S ⊆ family D B t, 1 ≤ S.card ∧ (S.card:ℝ) ≤ 2*loss α ∧
        DenseFiber A X (firstModulus t B * modulus S) (2^S.card*α) := by
  intro α
  let R := firstModulus t B
  let : NeZero (firstModulus t B) := ⟨(first_pos ht B).ne'⟩
  let Q := family D B t
  let C := (2^13 * loss α/d)^d
  have hl : 0 < loss α := by
    have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
    unfold α
    linarith
  have hC : 0 ≤ C := by unfold C; positivity
  apply or_iff_not_imp_right.mpr
  intro hno
  have hf (b : ZMod R) : levelEnergy (signal A X ξ b) (length X b) Q d ≤
      (length X b:ℝ)^2 * (α^2*C) := by
    obtain ⟨hn,ha0,hq⟩ := hsize b
    rcases GS α (length X b) Q d (signal A X ξ b) ha ha' hn ha0
      (fun q hq' => ⟨(family_size hq').1,(family_size hq').2.trans hq⟩)
      (family_pairwise D B t) hd hd' (fun x _ => signal_bound A X ξ b x) with hh|hh
    · exact hh.trans_eq (by unfold C; ring)
    obtain ⟨S,r,hs,hj,hj',hβ⟩ := hh
    exfalso
    exact hno ⟨S,hs,hj,hj',dense_signal b hx.le S r
      (mul_nonneg (by positivity) ha.le) hβ⟩
  apply (level_comparison h ξ hA hx.le).trans
  calc
    _ ≤ ↑R * ∑ b : ZMod R, (length X b:ℝ)^2 * (α^2*C) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => hf b) (Nat.cast_nonneg _)
    _ ≤ 2*X^2*(α^2*C) := by
      rw [← sum_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (total_length_sq R hx hr) (by positivity)
    _ = _ := by unfold C; ring

end GroupIntersective.Sparse
