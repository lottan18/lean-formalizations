import FunctionFieldBourgain.Laurent

/-! # Recovering the numerator

For a Laurent frequency x the residue approximation gives a polynomial
numerator, namely the integral part of gx. Reducedness in the finite
pairing implies coprimality of that numerator and g.
-/
noncomputable section
namespace FunctionFieldBourgain.AtInfinity
open Polynomial
variable {F : Type*} [Field F] {g f : F[X]} {x : LaurentSeries F}

/-- This is ord x < t with the convention ord 0 = −∞. -/
def OrdLT (x : LaurentSeries F) (t : ℝ) := x = 0 ∨ -(x.order:ℝ) < t

theorem ord_accuracy {k n : ℕ} {L : ℝ} (ha : Accuracy k n L (residue x) g) :
    OrdLT (embed g * x - embed (integralPart (embed g * x))) (-(k:ℝ)*n + L) := by
  let y := embed g * x - embed (integralPart (embed g * x))
  by_cases hy : y = 0
  · exact Or.inl hy
  have hpos : 0 < y.order := fractional_order hy
  right
  change -(y.order:ℝ) < _
  by_contra! h
  let j := (y.order-1).toNat
  have hj : (j:ℤ)+1 = y.order := by unfold j; omega
  have hj' : (j:ℝ)+1 = y.order := by exact_mod_cast hj
  have hz := ha (X^j) (pow_ne_zero _ X_ne_zero) (by rw [natDegree_X_pow]; linarith)
  rw [residue_mul_pow,hj] at hz
  apply coeff_first hy
  change (embed g * x - embed (integralPart (embed g * x))).coeff y.order = 0
  rw [HahnSeries.coeff_sub,hz,embed_coeff,if_neg (not_le.mpr hpos),sub_zero]

theorem close_small (hg : g ≠ 0) (hf : f.degree < g.degree) (x : LaurentSeries F) :
    residue x f = residue (embed (integralPart (embed g * x)) / embed g) f := by
  by_cases hf' : f = 0
  · simp [hf']
  rw [degree_eq_natDegree hf',degree_eq_natDegree hg] at hf
  have hlt : f.natDegree < g.natDegree := WithBot.coe_lt_coe.mp hf
  let a := integralPart (embed g * x)
  let y := embed g * x - embed a
  let z := embed f * x - embed f * (embed a / embed g)
  have he : z * embed g = embed f * y := by
    unfold z y
    rw [sub_mul,mul_assoc,mul_assoc,div_mul_cancel₀ _ (embed_ne hg),mul_comm x,mul_sub]
  apply sub_eq_zero.mp
  change (embed f * x).coeff 1 - (embed f * (embed a / embed g)).coeff 1 = 0
  rw [← HahnSeries.coeff_sub]
  change z.coeff 1 = 0
  by_cases hz : z = 0
  · simp [hz]
  have hy : y ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    exact mul_ne_zero hz (embed_ne hg) he
  have hord := congrArg HahnSeries.order he
  rw [HahnSeries.order_mul hz (embed_ne hg),HahnSeries.order_mul (embed_ne hf') hy,
    embed_order hg,embed_order hf'] at hord
  have hpos : 0 < y.order := fractional_order hy
  exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

theorem rational_kills {a : F[X]} (hg : g ≠ 0) (h : g ∣ f*a) :
    residue (embed a / embed g) f = 0 := by
  obtain ⟨b,hb⟩ := h
  change (embed f * (embed a / embed g)).coeff 1 = 0
  rw [← mul_div_assoc,← map_mul,hb,map_mul,mul_div_cancel_left₀ _ (embed_ne hg)]
  exact embed_residue _

theorem round_eq (hg : g.Monic) (x : LaurentSeries F) :
    roundFrac (residue x) g = residue (embed (integralPart (embed g * x)) / embed g) := by
  let a := integralPart (embed g * x)
  let β := residue (embed a / embed g)
  apply LinearMap.ext
  intro f
  change residue x (f %ₘ g) = β f
  have h := congrArg β (modByMonic_add_div f g)
  have hh : β (g * (f /ₘ g)) = 0 := rational_kills hg.ne_zero
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [map_add,hh,add_zero] at h
  exact (close_small hg.ne_zero (degree_modByMonic_lt f hg) x).trans h

theorem reduced_coprime (hr : Reduced g (roundFrac (residue x) g)) :
    IsCoprime (integralPart (embed g * x)) g := by
  let a := integralPart (embed g * x)
  have hg := hr.1.ne_zero
  rw [round_eq hr.1] at hr
  apply isCoprime_of_prime_dvd (by exact fun h => hg h.2)
  intro p hp ha hd
  obtain ⟨d,he⟩ := hd
  have hd' : d ≠ 0 := by intro hz; rw [he,hz,mul_zero] at hg; exact hg rfl
  have hdiv : g ∣ d := by
    apply hr.2.2
    intro f hf
    apply rational_kills hg
    change g ∣ f*a
    rw [he,mul_comm]
    exact mul_dvd_mul hf ha
  obtain ⟨b,hb⟩ := hdiv
  apply hp.not_isUnit
  apply isUnit_of_dvd_one
  exact ⟨b,mul_left_cancel₀ hd' (show d*1 = d*(p*b) by
    rw [mul_one,← mul_assoc,mul_comm d p,← he]; exact hb)⟩

/-- Convert a residue approximation to a coprime pair (a,g) with
the original order bound and the same loss. -/
theorem approx_pair {k n : ℕ} {L : ℝ} (ha : Approx k n L (residue x)) :
    ∃ a g : F[X], g.Monic ∧ IsCoprime a g ∧
      OrdLT (embed g * x - embed a) (-(k:ℝ)*n + L) ∧ (g.natDegree:ℝ) ≤ L := by
  obtain ⟨g,hg,hd,h⟩ := ha.reduced le_rfl
  exact ⟨_,g,hg.1,reduced_coprime hg,ord_accuracy h,hd⟩

end FunctionFieldBourgain.AtInfinity
