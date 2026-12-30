import Progressions.BadPrimeAdjust
import Progressions.BadPrimeSmall

/-! The normalized Euler product in one pair of Fourier variables.
The three factors are the principal zeta ratio, the truncation correction,
and the contribution of the primes dividing the primorial.

In the correlation estimate of Lott–Ponagandla §5 we use a pointwise
limit and an integrable polynomial majorant for all frequencies. For
§6 the correction in BadPrimeMoment replaces the dyadic estimates
(6.4) and (6.5) by the residue bound 2^n D (1/p + 1/H), uniformly in p.
The union of exceptional primes is counted once in badMass. -/

open Finset Real PrimeLattice.IndependentBases

noncomputable section
namespace Progressions.Selberg


open Filter PrimeBounds
open scoped Topology
variable {w : ℕ} {R ρ u : ℝ}

theorem windowCore_eq (hR : 1 < R) (hw : (w:ℝ) ≤ R^log R) (v : ℝ × ℝ) :
    windowCore w R v = mainZeta R v * tailAdjust R v *
      smallAdjust w (z R v.1) (z R v.2) := by
  have hx := z_positive hR v.1
  have hy := z_positive hR v.2
  have hl := pairLimit_ne hx hy
  have hs : pairPartial (z R v.1) (z R v.2) w ≠ 0 := prod_ne_zero_iff.mpr
    fun _ hp => pairLocal_ne hx.le hy.le (mem_smallPrimes.mp hp).1
  have he : mainZeta R v = (log R:ℂ)*pairLimit (z R v.1) (z R v.2) := by
    rw [mainZeta,pairLimit,mul_div_assoc]
  have hup : pairPartial (z R v.1) (z R v.2) (R ^ log R) =
      pairPartial (z R v.1) (z R v.2) w *
        ∏ p ∈ BadPrime.window w (R^log R), pairLocal (z R v.1) (z R v.2) p := by
    rw [pairPartial,primes_partition hw,prod_union (disjoint_window _ _)]
    rfl
  have hsm : smallAdjust w (z R v.1) (z R v.2) =
      (((primorial w).totient:ℂ)/primorial w) / pairPartial (z R v.1) (z R v.2) w := by
    rw [smallAdjust,prod_div_distrib,totient_ratio]
    rfl
  rw [windowCore,he,tailAdjust,hup,hsm,scale,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_natCast]
  have h0 : (primorial w:ℂ) ≠ 0 := by exact_mod_cast (primorial_pos w).ne'
  field_simp

theorem windowCore_limit (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hu : 0 < u) (v : ℝ × ℝ) :
    Tendsto (fun X : ℕ => windowCore (level ρ X) ((size ρ X : ℝ)^u) v) atTop
      (𝓝 (freq v.1 * freq v.2 / (freq v.1 + freq v.2))) := by
  have hr := core_scale_large hρ hρ' hu
  have h := (((mainZeta_limit v).comp hr).mul ((tailAdjust_limit v).comp hr)).mul (smallAdjust_limit hρ hρ' hu v)
  rw [mul_one,mul_one] at h
  apply h.congr'
  filter_upwards [window_available hρ hρ' hu] with X hx
  exact (windowCore_eq hx.1 hx.2 v).symm

theorem windowCore_bound (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hu : 0 < u) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ v : ℝ × ℝ,
      ‖windowCore (level ρ X) ((size ρ X : ℝ)^u) v‖ ≤ A * (1+‖v.1‖)^3 * (1+‖v.2‖)^3 := by
  obtain ⟨A,hA,ha⟩ := mainZeta_bound
  obtain ⟨B,hB,hb⟩ := smallAdjust_bound hρ hρ' hu
  have hr := core_scale_large hρ hρ' hu
  refine ⟨2*A*B,by positivity,?_⟩
  filter_upwards [window_available hρ hρ' hu,hb,hr.eventually ha,hr.eventually tailAdjust_two]
    with X hx hb ha ht
  intro v
  rw [windowCore_eq hx.1 hx.2,norm_mul,norm_mul]
  apply (mul_le_mul (mul_le_mul (ha v) (ht v) (norm_nonneg _) (by positivity))
    (hb v) (norm_nonneg _) (by positivity)).trans
  calc
    _ = 2*A*B*(1+‖v.1‖)^3*(1+‖v.2‖)^2 := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (norm_nonneg _); norm_num

end Progressions.Selberg
