import OddPowers.VMVTCorrelation

/-! Expanding the discrete mean identifies the tuple count as a
lower bound for its value. -/

noncomputable section
open Finset
namespace OddPowers.VMVT
namespace Grid
variable {M p H d s X : ℕ}
variable [NeZero M]

theorem spectrum (s X : ℕ) (x : Ω d M) :
    (∑ u ∈ tuples s X, packet u x) = (signal (wave d M) (Icc 1 X) x)^s := by
  unfold tuples packet
  rw [sum_prod_piFinset (g:=fun (_ : Fin s) i => wave d M i x)]
  simp [signal]

theorem spectrum_square (hs : 2*s=d*(d+1)) (x : Ω d M) :
    (∑ uv ∈ tuples s X ×ˢ tuples s X, packet uv.1 x * star (packet uv.2 x)) =
      ((‖signal (wave d M) (Icc 1 X) x‖ ^ power d : ℝ) : ℂ) := by
  have he : power d = s*2 := hs.symm.trans (mul_comm _ _)
  rw [sum_product]
  simp only [← mul_sum,← sum_mul,← star_sum,spectrum]
  rw [Complex.star_def]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,he,pow_mul]

theorem spectrum_total (hs : 2*s=d*(d+1)) :
    (∑ uv ∈ tuples s X ×ˢ tuples s X, (corr d M uv.1 uv.2).re) =
      ∑ x : Ω d M, ‖signal (wave d M) (Icc 1 X) x‖ ^ power d := by
  rw [← Complex.re_sum]
  unfold corr
  rw [sum_comm]
  simp only [spectrum_square hs,Complex.re_sum,Complex.ofReal_re]

theorem count_le_energy (hs : 2*s=d*(d+1)) (M X : ℕ) [NeZero M] :
    (VMVT.count d s X : ℝ) ≤ energy d (weight d M) (wave d M) (Icc 1 X) := by
  classical
  let T := tuples s X
  let V := (T ×ˢ T).filter (fun p : (Fin s → ℕ) × (Fin s → ℕ) =>
    ∀ j ∈ Icc 1 d, moment p.1 j = moment p.2 j)
  have he : VMVT.count d s X = V.card := by unfold V T VMVT.count; congr 2
  have hc : 0 < (Fintype.card (Ω d M):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold energy weight
  rw [he,← mul_sum,le_inv_mul_iff₀ hc,← spectrum_total hs,mul_comm]
  calc
    _ = ∑ _ ∈ V, (Fintype.card (Ω d M):ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ uv ∈ V, (corr d M uv.1 uv.2).re := by
      apply sum_congr rfl
      intro uv huv
      simp only [V,mem_filter] at huv
      rw [corr_eq huv.2,Complex.natCast_re]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (show V ⊆ T ×ˢ T by
      intro uv huv
      simp only [V,mem_filter] at huv
      exact huv.1)
      (fun _ _ _ => corr_nonneg _ _ _ _)

end Grid
end OddPowers.VMVT
end
