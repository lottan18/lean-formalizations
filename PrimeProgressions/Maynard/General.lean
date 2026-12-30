import Maynard.Parameters
import Maynard.Marginal
import Maynard.Variational

open Finset Real PrimeGaps Filter
open PrimeGaps.M016Asymp.A1_MuClosedForm
open PrimeGaps.M016Asymp.B1_IkTensorUpperBound.SimplexIntegralBound
noncomputable section
namespace Progressions.Twins

lemma large_M {B : ℝ} (hb : 0 < B) :
    ∀ᶠ k : ℕ in atTop, B < PrimeGaps.M k := by
  obtain ⟨A,T,ha,ht,hm,hq⟩ := choose_parameters B hb
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*T))] with k hk hT
  obtain _ | n := k
  · omega
  have hn : 1 ≤ n := by omega
  let K := ((n+1:ℕ):ℝ)
  have hK : 0 < K := by unfold K; positivity
  let f := tensorLp (n+1) (T:=T) ha
  have hi : ‖f‖^2 ≤ (gamma A T / K)^(n+1) := by
    rw [tensor_norm,div_pow,div_eq_inv_mul,gamma_formula A T ha ht]
    exact simplex_integral_bound (n+1) A T hk ha ht
  let q := log (1+A*T) / A
  have hj (i : Fin (n+1)) : (q/K)^2 * ((gamma A T/K)^n/2) ≤ PrimeGaps.J i f :=
    (mul_le_mul_of_nonneg_left (tensor_lower n hn ha ht hm) (sq_nonneg (q/K))).trans
      (tensor_J n hn ha ht hT i)
  have hs := sum_le_sum (s := univ) (fun i _ => hj i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have ht' : B * ‖f‖^2 < ∑ i, PrimeGaps.J i f :=
    (mul_le_mul_of_nonneg_left hi hb.le).trans_lt
      ((tensor_ratio hK hb (gamma_pos A T ha ht) hq).trans_le hs)
  have hf : f ≠ 0 := by
    intro he
    simp [he] at ht'
  exact ((lt_div_iff₀ (pow_pos (norm_pos_iff.mpr hf) 2)).mpr ht').trans_le M_ge

/-- For every m and all sufficiently large k, every admissible k-tuple
has the lower bound (1.1). The exponent may depend on the tuple. -/
theorem count_all (hv : BombieriVinogradov) (m : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ H : Finset ℕ, H.card = k → Admissible H →
      ∃ ε : ℝ, 0 < ε ∧ Count H m ε := by
  filter_upwards [eventually_ge_atTop 2,large_M (by positivity : 0 < 8*((m:ℝ)+1))]
    with k hk hM
  intro H hc ha
  have h := count_of_variational hv hk (sorted_admissible ha hc) hM
  rw [H.image_orderEmbOfFin_univ hc] at h
  exact h

end Progressions.Twins
