import OddPowers.VMVTImproveEnvelope

/-! The critical linear estimate from the separated mixed estimate. -/

noncomputable section
namespace OddPowers.VMVT
open Broad

theorem improve {p d l : ℕ} {η : ℝ} (hp : p.Prime) (hd : 1 ≤ d) (_hl : 1 ≤ l)
    (hld : l < d) (hr : Rescale p d) (hη : 0 < η)
    (hm : ∃ C : ℝ, 1 ≤ C ∧ ∃ H₀ : ℕ, ∀ H ≥ H₀, ∃ b : ℕ, 1 ≤ b ∧
      Mixed p d l H b (C * Real.exp (η * H) / (p:ℝ)^(b * (power d + 1)))) :
    Loss p d η := by
  obtain ⟨C,hC,H₀,hb⟩ := hm
  obtain ⟨u,hu,hu'⟩ := choose_u hη hd
  let A := coeff p (power d) (power l) u * (p:ℝ)^2 * C
  obtain ⟨D,hD,hB,hstep⟩ := envelope (A:=A) hη ((p:ℝ)^(H₀ * power d))
  have hd' : 0 < D := by linarith
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp.pos
  have hinit (H : ℕ) (hh : H ≤ H₀) : Linear p d H (D * Real.exp (η * H)) := by
    apply raise_linear (trivial_linear hp hd H)
    refine (pow_le_pow_right₀ hp' (Nat.mul_le_mul_right _ hh)).trans (hB.trans ?_)
    exact le_mul_of_one_le_right hd'.le (Real.one_le_exp_iff.mpr (by positivity))
  refine ⟨D,hD,?_⟩
  intro H
  induction H with
  | zero => exact hinit 0 (Nat.zero_le _)
  | succ H ih =>
    by_cases hh : H+1 ≤ H₀
    · exact hinit _ hh
    obtain ⟨b,_,h⟩ := hb (H+1) (by omega)
    have hC' : 0 < C := by linarith
    refine raise_linear (step hp hd hld.le hu (by positivity) (by positivity) hr ih h) ?_
    rw [hu', ← mul_assoc (_ * _) C]
    exact exp_step hstep H

end OddPowers.VMVT
end
