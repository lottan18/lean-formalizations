import Progressions.BoxMixed
import Progressions.PETRoots

/-! A common input for the rectangular forms in §§3 and 4. The bounds
on dimension and degree are independent of both accuracy parameters. -/

open Finset Filter
noncomputable section
namespace Progressions.Rect
open Reference BoxForms
variable {d m s t C W J K D : ℕ} {T : Finset ℕ} {w : ℝ} {χ : ℝ → ℝ}

def Estimate (d : ℕ) (T : Finset ℕ) (w : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∀ J K D C : ℕ, ForScales fun u h =>
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ [NeZero (size w X)],
    ∀ b ∈ residues d T (modulus w X),
    Condition J K D (modulus w X ^ C) (stepLimit h (size w X)).sqrt
      (stepLimit (2*h^2) (size w X)) (majorant (N:=size w X) T χ (modulus w X) u b) ε

theorem length_order {h : ℕ} (hh : 0 < h) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ stepLimit h N ∧
      stepLimit h N ≤ stepLimit (h^2) N ∧ stepLimit (h^2) N ≤ stepLimit (2*h^2) N := by
  filter_upwards [log_large 1] with N hn
  have h1 : h ≤ h^2 := by simpa only [sq] using Nat.le_mul_of_pos_right h hh
  exact ⟨Nat.le_floor (by simpa using one_le_pow₀ hn.le (n:=h)),
    Nat.floor_mono (pow_le_pow_right₀ hn.le h1),
    Nat.floor_mono (pow_le_pow_right₀ hn.le (by omega))⟩

theorem factor_bound (hw : 1 < W) (n C : ℕ) : n * W^C ≤ W^(n+C) := by
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hw).le

theorem Estimate.boxes (h : Estimate d T w χ) (hw : 0 < w) (hw' : w ≤ 1) :
    Rectangles d T w χ (full d T) := by
  intro m s C t _ _ _
  let j := max (m + (s+s*t)*2) (4*m + (4*s)*2)
  let k := max (2^s * 2^(s*t)) ((2^s)^4)
  let a := max (s+s*t) (4*s)
  obtain ⟨z,hz,hf⟩ := h j k (m+1) (a+C)
  refine ⟨z,hz,?_⟩
  intro u hu hu'
  filter_upwards [hf u hu hu',eventually_gt_atTop 0] with l hl hl'
  intro ε he
  filter_upwards [hl ε he,(size_large hw hw').eventually (length_order hl'),modulus_gt hw]
    with X hX hlen hW
  intro inst b hb q μ hq hμ
  have ha := factor_bound hW a C
  exact ⟨mixed (t:=t) (hX b hb) hq hμ hlen.2.1 hlen.2.2 (le_max_left _ _) (le_max_left _ _)
    ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans ha),
    fun I _ _ hi => grouped (M:=stepLimit (l^2) (size w X)) (I:=I) (hX b hb) hq hlen.2.1 hlen.2.2 hi (le_max_right _ _) (le_max_right _ _)
      ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans ha)⟩

end Progressions.Rect
