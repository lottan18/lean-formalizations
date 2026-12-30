import LottTheorems.Simplex.MinorCoordinates

/-! Proposition 7.1, integration of the product of normalized cut norms. -/
namespace LottTheorems.Simplex
noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal

def minorProduct {K : ℕ} (N : ℕ) (b : ℝ) (β : UnitAddTorus (SimplexEdge K)) : ℝ :=
  ∏ C : BalancedCut K, minorNorm N β C ^ (b * balancedCutWeight K)

theorem minorProduct_nonneg {K : ℕ} (N : ℕ) (b : ℝ) (β : UnitAddTorus (SimplexEdge K)) :
    0 ≤ minorProduct N b β :=
  prod_nonneg (fun C _ => Real.rpow_nonneg (analyticCutNorm_nonneg N C _) _)

/-- The scalar moment (7.5), on the ordered-pair edge torus in the count. -/
theorem minorProduct_full_moment {K N : ℕ} [NeZero N] (hK : 2 ≤ K) {A : ℝ} (hA : 0 ≤ A)
    (hcount : ((orthogonalMatrixPairs (K/2) (K-K/2) (K+1) N).card : ℝ) ≤
      A*(N:ℝ)^((K+1)*K-2*(K/2)*(K-K/2))) :
    (∫⁻ β : UnitAddTorus (SimplexEdge K), ENNReal.ofReal (minorProduct N (2*(K:ℝ)+4) β)) ≤
      ENNReal.ofReal ((∏ _C : BalancedCut K, A^(balancedCutWeight K)) *
        (N:ℝ)^(-(2*(K.choose 2:ℝ)))) := by
  let f (z : UnitAddTorus (UnorderedSimplexEdge K)) :=
    ∏ C : BalancedCut K, (ENNReal.ofReal (cutRectMoment N K
      (cutRectFrequency C (fun e => z e.val)))) ^ (balancedCutWeight K)
  have heq (β : UnitAddTorus (SimplexEdge K)) :
      ENNReal.ofReal (minorProduct N (2*(K:ℝ)+4) β) = f (minorUnordered K β) := by
    unfold minorProduct f
    rw [ENNReal.ofReal_prod_of_nonneg (fun C _ =>
      Real.rpow_nonneg (show 0 ≤ minorNorm N β C from analyticCutNorm_nonneg N C _) _)]
    apply prod_congr rfl
    intro C _
    have hm : 0 ≤ minorNorm N β C := analyticCutNorm_nonneg N C _
    rw [cutRectMoment_eq_norm_pow]
    change ENNReal.ofReal (minorNorm N β C ^ ((2*(K:ℝ)+4)*balancedCutWeight K)) =
      (ENNReal.ofReal (minorNorm N β C ^ (2*(K+2)))) ^ (balancedCutWeight K)
    rw [show 2*(K:ℝ)+4 = ((2*(K+2):ℕ):ℝ) by push_cast; ring, Real.rpow_mul hm,
        Real.rpow_natCast, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hm _) (balancedCutWeight_pos hK).le]
  simp_rw [heq]
  rw [(minorUnordered_preserving K).lintegral_comp_emb (minorUnordered K).measurableEmbedding f]
  exact full_cut_moment_of_matrix_bound N K hK A hA hcount

/-- The power extracted on the minor arcs. -/
def minorGamma (K d : ℕ) : ℝ := min 1 (balancedCutTau K d - K - 2)

def minorConstant (K d : ℕ) (A : ℝ) : ℝ :=
  (40:ℝ)^(minorGamma K d) * ∏ _C : BalancedCut K, A^(balancedCutWeight K)

theorem minorConstant_nonneg (K d : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ minorConstant K d A :=
  mul_nonneg (Real.rpow_nonneg (by norm_num) _) (prod_nonneg fun _ _ => Real.rpow_nonneg hA _)

/-- The gain from a single bad coordinate followed by the full torus estimate. -/
theorem minorProduct_integral {K d N : ℕ} [NeZero N] (hK : 2 ≤ K) (hd : 4*K+4 ≤ d)
    {A : ℝ} (hA : 0 ≤ A)
    (hcount : ((orthogonalMatrixPairs (K/2) (K-K/2) (K+1) N).card : ℝ) ≤
      A*(N:ℝ)^((K+1)*K-2*(K/2)*(K-K/2)))
    {Q R : ℝ} (hQ : 2 ≤ Q) (hQR : Q ≤ R) (hRN : R ≤ (N:ℝ)) :
    (∫⁻ β in (torusMajorArcs (K := K) Q R)ᶜ,
      ENNReal.ofReal (minorProduct N (2*balancedCutTau K d) β)) ≤
      ENNReal.ofReal (minorConstant K d A * Q^(-(minorGamma K d/(K.choose 2:ℝ))) *
        (N:ℝ)^(-(2*(K.choose 2:ℝ)))) := by
  let idx := simplexEdgeEnumeration K
  let cuts (e : Fin (K.choose 2)) :=
    univ.filter (fun C : BalancedCut K => orderedEdgeEquiv K (idx e) ∈ cutCoordinates C)
  obtain ⟨hγ,hτ⟩ := minor_cut_gamma_pos hK hd
  have h := minor_arc_cut_integral idx (Nat.choose_pos hK) hQ hQR hRN cuts
    (fun _ => balancedCutWeight K) (minorNorm N) (minorGamma K d) (balancedCutTau K d)
    (2*(K:ℝ)+4) (fun _ => (balancedCutWeight_pos hK).le)
    (fun e => balancedCut_weight_sum_at_edge hK (orderedEdgeEquiv K (idx e)))
    (fun _ C => analyticCutNorm_nonneg N C _) (fun _ C => analyticCutNorm_le_one N C _)
    (fun β e C hc => minorNorm_one_edge N β (idx e) C (mem_filter.mp hc).2)
    hγ.le (by positivity) hτ
  refine h.trans ((mul_le_mul_right (minorProduct_full_moment hK hA hcount) _).trans_eq ?_)
  have hQ0 : 0 ≤ Q := by linarith
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg hQ0 _))]
  unfold minorConstant
  congr 1
  ring

end
end LottTheorems.Simplex
