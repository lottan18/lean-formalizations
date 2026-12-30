import OddPowers.VMVTBroad

/-! Sum the linear recurrence. The coefficient paid for one-class
contributions is smaller than the prescribed exponential growth. -/

noncomputable section
open Finset
namespace OddPowers.VMVT.Broad

variable {Ω : Type} [Fintype Ω] {t : ℕ → ℕ} {w : Ω → ℝ} {f : ℕ → Ω → ℂ}
    {S T A B : Finset ℕ} {μ : ℕ → ℝ} {p d l H a b n i j : ℕ} {E L : ℝ}

lemma raise_linear {L' : ℝ} (h : Linear p d H L) (he : L ≤ L') : Linear p d H L' := by
  intro Ω _ t w f S μ E hw hμ hE hR hB
  exact (h t w f S μ E hw hμ hE hR hB).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hE) (pow_nonneg (mass_nn hμ S) _))

lemma choose_u {η : ℝ} (hη : 0 < η) (hd : 1 ≤ d) :
    ∃ u : ℝ, 1 < u ∧ u ^ power d = Real.exp (η/2) := by
  have hp : 0 < power d := lt_of_lt_of_le (show 0 < power 1 by decide) (power_mono hd)
  have hs : 0 < (power d:ℝ) := by exact_mod_cast hp
  refine ⟨Real.exp ((η/2) / power d), Real.one_lt_exp_iff.mpr (by positivity), ?_⟩
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hs.ne']

lemma envelope {η A : ℝ} (hη : 0 < η) (B : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ B ≤ D ∧ Real.exp (-(η/2)) * D + A ≤ D := by
  have ht := Real.exp_lt_one_iff.mpr (show -(η/2)<0 by linarith)
  let D := max (max 1 B) (A / (1-Real.exp (-(η/2))))
  have hm : max 1 B ≤ D := le_max_left _ _
  have hn : A / (1-Real.exp (-(η/2))) ≤ D := le_max_right _ _
  have he := (div_le_iff₀ (sub_pos.mpr ht)).mp hn
  exact ⟨D,(le_max_left _ _).trans hm,(le_max_right _ _).trans hm,by linarith⟩

lemma exp_step {η A D : ℝ} (h : Real.exp (-(η/2)) * D + A ≤ D) (H : ℕ) :
    Real.exp (η/2) * (D * Real.exp (η * H)) + A * Real.exp (η * (H+1:ℕ)) ≤
      D * Real.exp (η * (H+1:ℕ)) := by
  have he : Real.exp (η/2) * Real.exp (η*H) =
      Real.exp (-(η/2)) * Real.exp (η * (H+1:ℕ)) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = (Real.exp (-(η/2)) * D + A) * Real.exp (η * (H+1:ℕ)) := by
      rw [add_mul,mul_left_comm,he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

end OddPowers.VMVT.Broad
end
