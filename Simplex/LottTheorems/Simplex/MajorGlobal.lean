import LottTheorems.Simplex.MajorIntegral
import LottTheorems.Simplex.MajorComparison
import LottTheorems.Simplex.Assembly

/-! The mixed major-arc estimate (9.8) and the joint bounds for the induction. -/
namespace LottTheorems.Simplex
open MeasureTheory Filter Finset Topology SimplexDensity.LatticeCount
noncomputable section
variable {K d N B : ℕ}

theorem twice_edges_le (hK : 2 ≤ K) (hd : 4*K+4 ≤ d) : 2*K.choose 2 ≤ K*d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have h := Nat.add_one_mul_choose_eq k 1
  simp only [Nat.choose_one_right] at h
  exact (show 2*(k+1).choose 2 = (k+1)*k by linarith).trans_le
    (Nat.mul_le_mul_left _ (by omega))

theorem mixed_box_comparison {Δ : Fin K → Point d} (hK : 2 ≤ K)
    {c κ α M : ℝ} (hc : 0 < c) (hc1 : c < 1) (hs : MajorScale K B N κ c)
    {A : Finset (Point d)} (hα : 0 < α) (hcard : (A.card:ℝ) = α*(N:ℝ)^d)
    (hsub : A ⊆ box d N) (hfree : ¬HasSimilarCopy Δ A)
    (hM : M ≤ α*(N:ℝ)^c) (hind : SmallerScaleBound Δ M c N) {j : ℕ} (hj : j < K) :
    BoxComparison K d B N κ c (fun β =>
      ‖configurationFourierSum N (balancedInputs (fun _ => indicatorWeight A) (fun _ _ => α) j) β‖ /
        (majorComparisonConstant K d * (α^K * (N:ℝ)^(K*d)))) := by
  intro n hn a ha θ hθ
  have h := (hs.2 n hn).2.2.2 θ hθ
  have hq : (((n+1:ℕ):ℝ)) = (n:ℝ)+1 := by push_cast; rfl
  have hp := major_comparison a θ hK hc hc1 hα hcard hsub hfree hM hind hj
    (by rw [hq]; exact h)
  dsimp only at hp
  rw [hq] at hp
  exact hp

private theorem major_remove_normalization {ε C α : ℝ}
    (hC : 0 < C) (hn : 0 < N) (hα : 0 < α) (he : 2*K.choose 2 ≤ K*d)
    (Δ : Fin K → Point d) (F : Fin K → Point d → ℝ)
    (R : ℕ) (S : Set (UnitAddTorus (SimplexEdge K)))
    (hi : (∫ β in S, ‖configurationFourierSum N F β‖ / (C * (α^K * (N:ℝ)^(K*d)))) ≤
      ε/C * ((N:ℝ)^(2*K.choose 2))⁻¹) :
    ‖arcContribution Δ N R F S‖ ≤ ε*(α^K*(N:ℝ)^(countExponent K d)) := by
  rw [integral_div] at hi
  apply (arcContribution_norm_le Δ N R F S).trans
  apply ((div_le_iff₀ (by positivity)).mp hi).trans_eq
  have hN : (N:ℝ) ≠ 0 := by positivity
  rw [countExponent, pow_sub₀ _ hN he]
  field_simp

/-- Theorem 1.1's two mixed estimates obtained from the lattice mean, for any
fixed B > 1 and after choosing the cutoff exponent uniformly in the density. -/
theorem mixedArcBounds_of_matrix (Δ : Fin K → Point d) (model : BalancedMatrixBound K)
    (hK : 2 ≤ K) (hd : 4*K+4 ≤ d) (hB : 1 < B) : MixedArcBounds Δ B := by
  let L : ℝ := ↑(K.choose 2 + 3 : ℕ)
  have hL : 1 < L := by dsimp [L]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (K.choose 2)]
  let κ := 1/(2*L)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ1 : κ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hκL : κ*L < 1 := by
    dsimp [κ]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨C,γ,hC,hγ,hm⟩ := global_minor_of_matrix Δ model hK hd hB hκ hκ1
  have he := twice_edges_le hK hd
  apply mixedArcBounds_of_global_minor Δ he hC hκ hγ hm
  intro ε hε
  have hD := majorComparisonConstant_pos K d
  filter_upwards [major_integral_small model hK hd (div_pos hε hD),
    self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with c hsum hc hc1
  obtain ⟨Nc,hs⟩ := eventually_atTop.mp (eventually_major_scale K hB hκ hκ1 hκL (show 0<c from hc))
  refine ⟨Nc,?_⟩
  intro N₀ h₀ N hN A hA hfree α hbad hind j hj F
  have hs' := hs N (h₀.trans hN.le)
  have hn := hs'.1
  have hα : 0 < α := by
    apply pos_of_mul_pos_left (b := (N:ℝ)^c) _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact lt_of_le_of_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _) hbad
  have hcard : (A.card:ℝ) = α*(N:ℝ)^d := by dsimp [α]; field_simp
  apply major_remove_normalization hD hn hα he
  refine hsum B N κ hs' _ ((continuous_configurationFourierSum N F).norm.div_const _)
    (fun β => div_nonneg (norm_nonneg _) (mul_nonneg hD.le (mul_nonneg (pow_nonneg hα.le _) (pow_nonneg (Nat.cast_nonneg _) _)))) ?_
  exact mixed_box_comparison hK hc hc1 hs' hα hcard hA hfree hbad.le hind hj

end
end LottTheorems.Simplex
