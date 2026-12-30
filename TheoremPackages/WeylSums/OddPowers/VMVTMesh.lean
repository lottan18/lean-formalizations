import OddPowers.VMVTSlope

/-! Clear the denominators of all the scales for a finite number of steps. -/
noncomputable section
open Finset
namespace OddPowers.VMVT


variable {d n l a b H : ℕ}

/-- A common grid for the two recursive calls in the mixed inequality. -/
def mesh (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, l => if l=0 then 1 else
      l * mesh d n (d-l) * mesh d n (l-1) * d

lemma mesh_pos (hd : 0 < d) (n l : ℕ) : 1 ≤ mesh d n l := by
  induction n generalizing l with
  | zero => exact le_rfl
  | succ n ih =>
    rw [mesh]
    split
    · exact le_rfl
    · rename_i hl
      have := Nat.pos_of_ne_zero hl
      have h₁ : 0 < mesh d n (d-l) := ih _
      have h₂ : 0 < mesh d n (l-1) := ih _
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos this h₁) h₂) hd

lemma mesh_step (hl : 1 ≤ l) (hld : l < d) (hb : 1 ≤ b)
    (hm : mesh d (n+1) l ∣ b) (hH : mesh d (n+1) l * b ≤ H) :
    ∃ a, 1 ≤ a ∧ a ≤ H ∧ b ≤ H ∧ l*a = (d-l+1)*b ∧
      mesh d n (d-l) ∣ a ∧ mesh d n (d-l)*a ≤ H ∧
      mesh d n (l-1) ∣ b ∧ mesh d n (l-1)*b ≤ H := by
  rw [mesh,if_neg (by omega : l ≠ 0)] at hm hH
  let u := mesh d n (d-l)
  let v := mesh d n (l-1)
  have hd : 0 < d := by omega
  have hu : 1 ≤ u := mesh_pos hd _ _
  have hv : 1 ≤ v := mesh_pos hd _ _
  change l*u*v*d ∣ b at hm
  change l*u*v*d*b ≤ H at hH
  obtain ⟨r,hr⟩ := hm
  let a := (d-l+1)*u*v*d*r
  have ha : l*a = (d-l+1)*b := by rw [hr]; unfold a; ring
  have ha0 : 1 ≤ a := by
    by_contra! hh
    rw [show a = 0 by omega,mul_zero] at ha
    exact (Nat.mul_pos (Nat.succ_pos _) hb).ne ha
  have he : a ≤ d*b := by
    calc a ≤ l*a := Nat.le_mul_of_pos_left _ hl
         _ = _ := ha
         _ ≤ _ := Nat.mul_le_mul_right b (by omega)
  have h₁ : u * a ≤ H := by
    apply le_trans _ hH
    calc
      u * a ≤ u * (d*b) := Nat.mul_le_mul_left _ he
      _ = 1 * u * 1 * d * b := by ring
      _ ≤ _ := by gcongr
  have h₂ : v * b ≤ H := by
    apply le_trans _ hH
    calc
      v*b = 1 * 1 * v * 1 * b := by ring
      _ ≤ _ := by gcongr; omega
  refine ⟨a,ha0,(Nat.le_mul_of_pos_left _ hu).trans h₁,(Nat.le_mul_of_pos_left _ hv).trans h₂,
    ha,⟨(d-l+1)*v*d*r,?_⟩,h₁,⟨l*u*d*r,?_⟩,h₂⟩
  · change a = u * _
    unfold a
    ring
  change b = v * _
  rw [hr]
  ring

def cost (d n l : ℕ) (η δ C : ℝ) (H b : ℕ) :=
  C * Real.exp ((η + δ) * H - slope d n l * η * b)

lemma cost_nonneg (d n l : ℕ) (η δ : ℝ) {C : ℝ} (hc : 1 ≤ C) (H b : ℕ) :
    0 ≤ cost d n l η δ C H b :=
  mul_nonneg (by linarith) (Real.exp_pos _).le

lemma slope_identity (hl : 1 ≤ l) (ha : l*a = (d-l+1)*b) (n : ℕ) :
    slope d n (d-l) * a + ((d-l:ℕ):ℝ) * (slope d n (l-1) * b) =
    ((d-l:ℕ)+1:ℝ) * (slope d (n+1) l * b) := by
  have he : (l:ℝ) * a = ((d-l:ℕ)+1:ℝ) * b := by exact_mod_cast ha
  have h₁ : (l:ℝ) ≠ 0 := by positivity
  have h₂ : ((d-l:ℕ)+1:ℝ) ≠ 0 := by positivity
  have ea : (a:ℝ) = (((d-l:ℕ):ℝ)+1)*b/l := (eq_div_iff h₁).mpr (by rw [mul_comm,he])
  rw [slope_succ _ _ hl,ea]
  field_simp

end OddPowers.VMVT
end

