import GroupIntersective.SieveScale

/-! Appendix A, equation (A.2), conditional only on the cited
fundamental lemma, A.1. -/
noncomputable section
open Finset Polynomial Real
open scoped Classical
namespace GroupIntersective.Sieve

variable {h : ℤ[X]} (hi : IsIntersective h)

theorem count_sifted (hk : 2 ≤ h.natDegree) (hA : FundamentalLemma) :
    ∃ K : ℝ, 0 < K ∧ ∀ ℓ : ℕ, 0 < ℓ → ∀ (U : ℝ) (q : ℕ) (b : ℤ) (v u H : ℝ),
      3 ≤ U → 0 < H → sieveC * log U * log (log U) ≤ log H →
      Complete (auxiliary hi ℓ) U q → v ≤ u → u-v ≤ H →
      let f := auxiliary hi ℓ
      |(((spanI v u).filter (sifted (E f U q b) (2*U))).card:ℝ) -
        (u-v)*V (g f U q) (2*U)| ≤ K * sieveError U H := by
  obtain ⟨A,hA1,hDim⟩ := equation_A_1 hi hk
  obtain ⟨R,hR,hrem⟩ := sum_remainder hi hk
  let k := h.natDegree-1
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by dsimp [k]; omega)
  obtain ⟨C,hC,hfund⟩ := hA k A hk' hA1
  have he := errorConstant_pos k
  refine ⟨C*(1+R*errorConstant k),by positivity,?_⟩
  intro ℓ hℓ U q b v u H hU hH hl hcomp hvu hlen f
  have hd : 2 ≤ f.natDegree := by unfold f; rwa [auxiliary_degree hi hℓ]
  rcases hvu.eq_or_lt with hvu | hvu
  · subst u
    simp only [spanI,Ioc_self,filter_empty,card_empty,Nat.cast_zero,sub_self,zero_mul,abs_zero]
    unfold sieveError
    positivity
  have hlevel := level_ge hU hl
  have hmain := hfund (depth U H) (level H) (2*U) (g f U q) (E f U q b)
    (spanI v u) (fun _ => 1) (u-v) (remainder f U q b v u)
    (depth_ge hU hl) (by linarith) (level_root hU hl) (fun _ => g_bounds hd U q)
    (hDim ℓ hℓ U q) (fun _ _ => zero_le_one) (sub_pos.mpr hvu)
    (fun _ _ => by simp [remainder])
  simp only [sum_const,nsmul_eq_mul,mul_one] at hmain
  have hfirst : exp (-depth U H)*(u-v)*V (g f U q) (2*U) ≤ sieveError U H := by
    apply (mul_le_of_le_one_right (mul_nonneg (exp_pos _).le (sub_nonneg.mpr hvu.le))
      (V_bounds hd U q _).2).trans
    rw [sieveError,mul_comm H]
    exact mul_le_mul (depth_error hU hl) hlen (sub_nonneg.mpr hvu.le) (exp_pos _).le
  have hsecond := (hrem ℓ hℓ U q hcomp b v u (level H) hvu.le hlevel).trans
    (mul_le_mul_of_nonneg_left (equation_A_4 hH hU hl k) hR.le)
  apply hmain.trans
  rw [mul_assoc C,add_mul,one_mul,mul_assoc R]
  exact mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hC.le

def allowed (f : ℤ[X]) (U : ℝ) (q : ℕ) (b n : ℤ) : Prop :=
  W f U n ∧ n ≡ b [ZMOD (q:ℤ)]

def mainFactor (f : ℤ[X]) (U : ℝ) (q : ℕ) := ∏ p ∈ sievePrimes f U q, localFactor f p

theorem equation_A_2 (hk : 2 ≤ h.natDegree) (hA : FundamentalLemma) :
    ∃ K : ℝ, 0 < K ∧ ∀ ℓ : ℕ, 0 < ℓ → ∀ (U : ℝ) (q : ℕ) (b : ℤ) (v u H : ℝ),
      3 ≤ U → 0 < q → 0 < H → sieveC * log U * log (log U) ≤ log (H/q) →
      Complete (auxiliary hi ℓ) U q → Wq (auxiliary hi ℓ) U q b → v ≤ u → u ≤ v+H →
      let f := auxiliary hi ℓ
      |(((spanI v u).filter (allowed f U q b)).card:ℝ) -
        (u-v)/q * mainFactor f U q| ≤ K * sieveError U (H/q) := by
  obtain ⟨K,hK,hbound⟩ := count_sifted hi hk hA
  refine ⟨K,hK,?_⟩
  intro ℓ hℓ U q b v u H hU hq hH hl hcomp hb hvu hu f
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hU' : 0 < U := by linarith
  have ht := hbound ℓ hℓ U q b ((v-b)/q) ((u-b)/q) (H/q)
    hU (by positivity) hl hcomp (div_le_div_of_nonneg_right (by linarith) hq'.le)
    (by rw [← sub_div,sub_sub_sub_cancel_right]; exact div_le_div_of_nonneg_right (by linarith) hq'.le)
  dsimp only at ht
  rw [← sub_div,sub_sub_sub_cancel_right,V_eq _ hU'] at ht
  have he : ((spanI v u).filter (allowed f U q b)).card =
      ((scaledI v u q b).filter (sifted (E f U q b) (2*U))).card := by
    trans ((spanI v u).filter fun n => W f U n ∧ n ≡ b [ZMOD (q:ℤ)]).card
    · exact congrArg Finset.card (filter_congr (fun _ _ => Iff.rfl))
    rw [card_congr_class (W f U) hq]
    congr 1
    exact filter_congr fun m _ => (sifted_iff hU' hb m).symm
  rw [he]
  exact ht

end GroupIntersective.Sieve
