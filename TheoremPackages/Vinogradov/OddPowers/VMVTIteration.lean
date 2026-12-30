import OddPowers.VMVTStep
import OddPowers.VMVTCost

/-! Iterating at a finite set of exact scales avoids taking one-sided
limits of the optimal mixed exponents. -/
noncomputable section
open Finset
namespace OddPowers.VMVT


variable {p d l n : ℕ} {η δ : ℝ}

def Estimate (p d n l : ℕ) (η δ : ℝ) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ H b : ℕ, 1 ≤ b → mesh d n l ∣ b → mesh d n l * b ≤ H →
    Mixed p d l H b (cost d n l η δ C H b)

lemma linear_case (hp : p.Prime) (hd : 1 ≤ d) (hdp : d < p)
    (loss : Loss p d η) (hδ : 0 < δ) (n : ℕ) : Estimate p d n 0 η δ := by
  obtain ⟨C,hC,h⟩ := loss
  refine ⟨C,hC,?_⟩
  intro H b hb _ hH
  have hbH : b ≤ H := le_trans (Nat.le_mul_of_pos_left b (mesh_pos hd n 0)) hH
  intro Ω iΩ
  refine Mixed.up (mixed_zero hp hd hdp hb hbH (h (H-b))) ?_
  rw [cost,slope_zero,Nat.cast_sub hbH]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
  linarith [mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) H)]

lemma initial_estimate (hp : p.Prime) (hd : 1 ≤ d) (hdp : d < p)
    (loss : Loss p d η) (hδ : 0 < δ) (hl : l < d) :
    Estimate p d 0 l η δ := by
  by_cases e : l = 0
  · subst l; exact linear_case hp hd hdp loss hδ _
  obtain ⟨C,hC,h⟩ := loss
  refine ⟨C,hC,?_⟩
  intro H b _ _ _ Ω iΩ
  have hC' : 0 ≤ C := by linarith
  refine Mixed.up (mixed_linear hl.le hd (by positivity) (h H)) ?_
  simp only [cost,slope,if_neg e,zero_mul,sub_zero]
  gcongr
  linarith

theorem iterations (hp : p.Prime) (hd : 1 ≤ d) (hdp : d < p)
    (lower : ∀ i, 1 ≤ i → i < d → Critical p i)
    (loss : Loss p d η) (n : ℕ) (hl : l < d) (hδ : 0 < δ) :
    Estimate p d n l η δ := by
  induction n generalizing l δ with
  | zero => exact initial_estimate hp hd hdp loss hδ hl
  | succ n ih =>
    by_cases e : l = 0
    · subst l; exact linear_case hp hd hdp loss hδ _
    have hl' : 1 ≤ l := by omega
    have hδ' := half_pos hδ
    obtain ⟨U,hU,hu⟩ := ih (l:=d-l) (by omega) hδ'
    obtain ⟨V,hV,hv⟩ := ih (l:=l-1) (by omega) hδ'
    obtain ⟨C,hC,hc⟩ := lower l hl' hl _ hδ'
    have hUV := one_le_mul_of_one_le_of_one_le hU hV
    refine ⟨C*(U*V),one_le_mul_of_one_le_of_one_le hC hUV,?_⟩
    intro H b hb hmesh hH
    obtain ⟨a,ha,haH,hbH,eq,hau,huH,hbv,hvH⟩ := mesh_step hl' hl hb hmesh hH
    have hC' : 0 ≤ C := by linarith
    intro Ω iΩ
    exact mixed_step hp hdp hl' hl ha hb hbH eq.le
      (cost_nonneg _ _ _ _ _ hU _ _) (cost_nonneg _ _ _ _ _ hV _ _)
      (cost_nonneg _ _ _ _ _ hUV _ _) (mul_nonneg hC' (Real.exp_pos _).le)
      (cost_interpolation hl' eq n H hU hV η (δ/2)) (cost_restrict _ _ _ _ haH hδ η hC hUV)
      (hc (a-1)) (hu H a ha hau huH) (hv H b hb hbv hvH)

end OddPowers.VMVT
end

