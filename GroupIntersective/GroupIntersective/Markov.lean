import GroupIntersective.Weighted
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal

/-! Equation (8.11) by Markov's inequality at the endpoint, and
the final alternative error estimate in Proposition 7.2. -/
noncomputable section
open Polynomial Real
namespace GroupIntersective
open Sieve

theorem markov_endpoint (f : ℤ[X]) {Y M : ℝ} (hY : 2 ≤ Y) (hM : 0 < M)
    (hb : ∀ x ∈ Set.Icc 1 Y, |evalR f x| ≤ M) :
    evalR f.derivative Y ≤ 4*(f.natDegree:ℝ)^2 * (M/Y) := by
  let L := C ((Y-1)/2) * X + C ((Y+1)/2)
  let P := C M⁻¹ * (f.map (algebraMap ℤ ℝ)).comp L
  have hL : L.natDegree ≤ 1 := by
    unfold L
    rw [natDegree_add_C]
    exact (natDegree_C_mul_le _ _).trans_eq natDegree_X
  have hdeg : P.degree ≤ f.natDegree := by
    apply degree_le_of_natDegree_le
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_comp]
    exact (Nat.mul_le_mul natDegree_map_le hL).trans_eq (mul_one _)
  have hp : ∀ x ∈ Set.Icc (-1) 1, |P.eval x| ≤ 1 := by
    rintro x ⟨hx,hx'⟩
    have harg : L.eval x ∈ Set.Icc 1 Y := by
      simp only [L,eval_add,eval_mul,eval_X,eval_C,Set.mem_Icc]
      constructor <;> nlinarith
    unfold P
    rw [eval_mul,eval_C,eval_comp,eval_map_algebraMap,abs_mul,
      abs_of_pos (inv_pos.mpr hM),inv_mul_le_iff₀ hM,mul_one]
    exact hb _ harg
  have h := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k:=1) (le_refl (1:ℝ)) hdeg hp
  have he : L.eval 1 = Y := by simp [L]; ring
  have hL' : L.derivative = C ((Y-1)/2) := by simp [L]
  simp only [Function.iterate_one,Chebyshev.derivative_T_eval_one,Int.cast_natCast,
    P,derivative_C_mul,derivative_comp,hL',derivative_map,eval_mul,eval_comp,eval_C,
    he,eval_map_algebraMap] at h
  rw [inv_mul_le_iff₀ hM] at h
  change (Y-1)/2 * evalR f.derivative Y ≤ _ at h
  have hy : 0 < Y := by linarith
  apply le_trans ((le_div_iff₀' (show 0 < (Y-1)/2 by linarith)).mpr h)
  have hden : 0 < Y-1 := by linarith
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (f.natDegree:ℝ)) (show 0 ≤ Y-2 by linarith)]

variable {h : ℤ[X]} (hi : IsIntersective h) (hs : PositiveShape h)

include hs in
theorem equation_8_11 {ℓ : ℕ} (hℓ : 0 < ℓ) {Y x : ℝ} (hY : 2 ≤ Y)
    (hx : x ∈ Set.Icc 1 Y) :
    let f := auxiliary hi ℓ
    evalR f.derivative x ≤ evalR f.derivative Y ∧
      evalR f.derivative Y ≤ 4*(h.natDegree:ℝ)^2 * (evalR f Y/Y) := by
  intro f
  have hpos := fun z hz => equation_4_4 hi hs hℓ (t:=z) hz
  refine ⟨evalR_mono hx.2 (fun z hz => (hpos z (hx.1.trans hz.1)).2.2.le),?_⟩
  have hd : f.natDegree = h.natDegree := auxiliary_degree hi hℓ
  rw [← hd]
  apply markov_endpoint f hY (hpos _ (by linarith)).1
  intro t ht
  rw [abs_of_pos (show 0 < evalR f t from (hpos t ht.1).1)]
  exact evalR_mono ht.2 (fun z hz => (hpos z (ht.1.trans hz.1)).2.1.le)

include hs in
theorem proposition_7_2_endpoint (hk : 2 ≤ h.natDegree) (hA : FundamentalLemma) :
    ∃ K : ℝ, 0 < K ∧ ∀ ℓ : ℕ, 0 < ℓ → ∀ (U : ℝ) (q : ℕ) (b : ℤ) (v t H Y : ℝ),
      3 ≤ U → 0 < q → 1 ≤ v → 0 < H → sieveC * log U * log (log U) ≤ log (H/q) →
      Complete (auxiliary hi ℓ) U q → Wq (auxiliary hi ℓ) U q b →
      v ≤ t → t ≤ v+H → v+H ≤ Y →
      let f := auxiliary hi ℓ
      |weightedCount f (allowed f U q b) v t -
        (evalR f t - evalR f v)/q * mainFactor f U q| ≤
          K * sieveError U (H/q) * (evalR f Y / Y) := by
  obtain ⟨K,hK,hbound⟩ := proposition_7_2 hi hk hs hA
  refine ⟨K*(4*(h.natDegree:ℝ)^2),by positivity,?_⟩
  intro ℓ hℓ U q b v t H Y hU hq hv hH hl hcomp hb hvt ht hY f
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hlarge : 1 ≤ H/q := by
    rw [← level_square (by positivity : 0 < H/q)]
    nlinarith [level_ge hU hl]
  have hY' : 2 ≤ Y := by
    rw [le_div_iff₀ (by positivity)] at hlarge
    linarith
  have hd := equation_8_11 hi hs hℓ hY' (x:=v+H) ⟨by linarith,hY⟩
  apply (hbound ℓ hℓ U q b v t H hU hq hv hH hl hcomp hb hvt ht).trans
  rw [mul_right_comm K (4*(h.natDegree:ℝ)^2),mul_assoc (K*_)]
  exact mul_le_mul_of_nonneg_left (hd.1.trans hd.2) (by unfold sieveError; positivity)

end GroupIntersective
