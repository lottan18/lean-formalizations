import LottTheorems.Simplex.ScaleMultiplier
import LottTheorems.Simplex.ScaleDisplacement

/-! # From the pointwise comparison (9.6) and the weighted moment to (9.8) -/

namespace LottTheorems.Simplex
open Filter Topology MeasureTheory Finset
noncomputable section

/-- With normalized input |Sβ|/(αᴷNᴷᵈ), the comparison (9.6) and the weighted moment
bound imply a uniform o(1)N⁻²ᴸ bound after integrating the major-arc boxes. The moment
bound M is independent of the cutoff and of c. Denominators are n+1. -/
theorem major_boxes_small (E : Type*) [Fintype E] {K γ : ℝ} (hK : 1 ≤ K) (hγ : 0 < γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ (N M : ℝ), 0 < N → ∀ (S : Finset ℕ)
      (B : (n : ℕ) → Finset (E → ZMod (n+1)))
      (D : (n : ℕ) → (E → ZMod (n+1)) → Set (E → ℝ))
      (F W u : (n : ℕ) → (E → ZMod (n+1)) → (E → ℝ) → ℝ),
      let t := fun (n : ℕ) (θ : E → ℝ) ↦ ((n:ℝ)+1)*(1+N^2*‖θ‖)
      (∀ n ∈ S, ∀ a ∈ B n, MeasurableSet (D n a)) →
      (∀ n ∈ S, ∀ a ∈ B n, IntegrableOn (F n a) (D n a)) →
      (∀ n ∈ S, ∀ a ∈ B n, IntegrableOn (fun θ ↦ (t n θ)^γ*W n a θ) (D n a)) →
      (∀ n ∈ S, ∀ a ∈ B n, ∀ θ ∈ D n a,
        0 ≤ W n a θ ∧ 0 < u n a θ ∧ u n a θ ≤ (2/c)*(t n θ)^((Fintype.card E)+3) ∧
        F n a θ ≤ densityMultiplier K c (u n a θ)*W n a θ + c/(t n θ)^((Fintype.card E)+2)) →
      (∑ n ∈ S, ∑ a ∈ B n, ∫ θ in D n a, (t n θ)^γ*W n a θ) ≤ M*(N^(2*(Fintype.card E)))⁻¹ →
      (∑ n ∈ S, ∑ a ∈ B n, ∫ θ in D n a, F n a θ) ≤
        (ε*M+c*((∑' n : ℕ, 1/((n:ℝ)+1)^2)*(∫ θ, displacementProfile E 1 θ)))*(N^(2*(Fintype.card E)))⁻¹ := by
  have hm : (0:ℝ) ≤ ((Fintype.card E)+3:ℕ) := Nat.cast_nonneg _
  filter_upwards [self_mem_nhdsWithin, densityMultiplier_uniformly_small hK hm hγ hε] with c hc hmult
  have hc' : 0 < c := hc
  intro N M hN S B D F W u t hD hF hW hpt hmoment
  let V n a (θ : E → ℝ) := (t n θ)^γ*W n a θ
  let J (n : ℕ) (θ : E → ℝ) := c/(t n θ)^((Fintype.card E)+2)
  have hJ (n : ℕ) : Integrable (J n) := by
    have he : J n = fun θ ↦ (c/((n:ℝ)+1)^((Fintype.card E)+2))*displacementProfile E N θ := by
      funext θ
      dsimp [J,t,displacementProfile]
      rw [mul_pow, div_mul_eq_div_div, div_eq_mul_inv _ ((1+N^2*‖θ‖)^((Fintype.card E)+2))]
    rw [he]
    exact (integrable_displacementProfile E hN).const_mul _
  have hsingle (n) (hn : n ∈ S) (a) (ha : a ∈ B n) :
      (∫ θ in D n a, F n a θ) ≤
        ε*(∫ θ in D n a, V n a θ) + ∫ θ in D n a, J n θ := by
    rw [← integral_const_mul, ← integral_add ((hW n hn a ha).const_mul ε) (hJ n).integrableOn]
    apply integral_mono_ae (hF n hn a ha) (((hW n hn a ha).const_mul ε).add (hJ n).integrableOn)
    filter_upwards [ae_restrict_mem (hD n hn a ha)] with θ hθ
    obtain ⟨hw,hu,hcap,hf⟩ := hpt n hn a ha θ hθ
    have ht : 1 ≤ t n θ := by
      dsimp [t]
      nlinarith only [(Nat.cast_nonneg n : (0:ℝ) ≤ ↑n), mul_nonneg (sq_nonneg N) (norm_nonneg θ),
        mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (sq_nonneg N) (norm_nonneg θ))]
    have h := hmult _ _ ht hu (by simpa only [Real.rpow_natCast] using hcap)
    exact hf.trans (add_le_add_left (by simpa only [mul_assoc,V] using mul_le_mul_of_nonneg_right h hw) _)
  calc
    _ ≤ ∑ n ∈ S, ∑ a ∈ B n, (ε*(∫ θ in D n a, V n a θ) + ∫ θ in D n a, J n θ) :=
      sum_le_sum fun n hn ↦ sum_le_sum fun a ha ↦ hsingle n hn a ha
    _ = ε*(∑ n ∈ S, ∑ a ∈ B n, ∫ θ in D n a, V n a θ) +
        ∑ n ∈ S, ∑ a ∈ B n, ∫ θ in D n a, J n θ := by
      simp only [sum_add_distrib,mul_sum]
    _ ≤ ε*(M*(N^(2*(Fintype.card E)))⁻¹) + _ :=
      add_le_add (mul_le_mul_of_nonneg_left hmoment hε.le) (major_displacement_error_le E S B D hc'.le hN)
    _ = _ := by ring

end
end LottTheorems.Simplex
