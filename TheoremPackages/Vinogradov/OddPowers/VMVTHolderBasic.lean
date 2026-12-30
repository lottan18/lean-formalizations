import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp

/-! Finite Hölder in the form obtained after raising to an
integral power. The exponents m=0 and n=0 are permitted. -/
noncomputable section
open Finset
namespace OddPowers.VMVT
namespace Holder

variable {Ω : Type} [Fintype Ω]

private lemma rpow_cancel {x : ℝ} (hx : 0≤x) {k : ℕ} (hk : 0<k) (m : ℕ) :
    (x^((k:ℝ)/m)⁻¹)^k=x^m := by
  rw [inv_div,←Real.rpow_mul_natCast hx,div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]

lemma sum_pow {k m n : ℕ} (hk : k=m+n) (hk' : 0<k)
    {X Y Z : Ω → ℝ} (hx : ∀ x, 0≤X x) (hy : ∀ x, 0≤Y x) (hz : ∀ x, 0≤Z x)
    (he : ∀ x, (X x)^k=(Y x)^m*(Z x)^n) :
    (∑ x, X x)^k ≤ (∑ x, Y x)^m * (∑ x, Z x)^n := by
  by_cases hm : m=0
  · subst m
    have h : X=Z := by
      funext x
      apply (pow_left_inj₀ (hx x) (hz x) hk'.ne').mp
      simpa [hk] using he x
    simp [h,hk]
  by_cases hn : n=0
  · subst n
    have h : X=Y := by
      funext x
      apply (pow_left_inj₀ (hx x) (hy x) hk'.ne').mp
      simpa [hk] using he x
    simp [h,hk]
  have hm' : 0<(m:ℝ) := by positivity
  have hn' : 0<(n:ℝ) := by positivity
  have h₀ : 0<(k:ℝ) := by positivity
  have he' : (k:ℝ)=m+n := by exact_mod_cast hk
  let p : ℝ := k / (m:ℝ)
  let q : ℝ := k / (n:ℝ)
  have hp : 0<p := div_pos h₀ hm'
  have hq : 0<q := div_pos h₀ hn'
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    constructor
    · exact (one_lt_div hm').mpr (by linarith)
    · unfold p q
      rw [inv_div,inv_div,←add_div,←he',div_self h₀.ne']
  have hx' (x : Ω) : X x = (Y x)^p⁻¹ * (Z x)^q⁻¹ := by
    apply (pow_left_inj₀ (hx x) (mul_nonneg (Real.rpow_nonneg (hy x) _)
      (Real.rpow_nonneg (hz x) _)) hk'.ne').mp
    rw [he,mul_pow,rpow_cancel (hy x) hk',rpow_cancel (hz x) hk']
  have ht := Real.inner_le_Lp_mul_Lq_of_nonneg univ
    (f:=fun x => (Y x)^p⁻¹) (g:=fun x => (Z x)^q⁻¹) hpq
    (fun x _ => Real.rpow_nonneg (hy x) _) (fun x _ => Real.rpow_nonneg (hz x) _)
  simp only [←hx',Real.rpow_inv_rpow (hy _) hp.ne',Real.rpow_inv_rpow (hz _) hq.ne',one_div] at ht
  have hu := pow_le_pow_left₀ (sum_nonneg (fun x _ => hx x)) ht k
  rw [mul_pow,rpow_cancel (sum_nonneg (fun x _ => hy x)) hk',
    rpow_cancel (sum_nonneg (fun x _ => hz x)) hk'] at hu
  exact hu

end Holder
end OddPowers.VMVT
end
