import GroupIntersective.FixedDivisor
import Mathlib.RingTheory.Localization.Integral

/-! The uniform integer required in the content bound (Lemma 6.2).
At the roots of f where g is nonzero the latter has a common
polynomial inverse over ℚ. Clear its denominator once. -/
noncomputable section
open Polynomial
open scoped nonZeroDivisors
namespace GroupIntersective

private theorem inverse_on_roots (g f : ℚ[X]) (hf : f ≠ 0) :
    ∃ v : ℚ[X], ∀ (R : Type) [CommRing R] [IsDomain R] (φ : ℚ[X] →+* R),
      φ f = 0 → φ g ≠ 0 → φ g * φ v = 1 := by
  let d := EuclideanDomain.gcd f g
  obtain ⟨u,hu⟩ := EuclideanDomain.gcd_dvd_left f g
  have hd : d ≠ 0 := left_ne_zero_of_mul (hu ▸ hf)
  have hu' : u ≠ 0 := right_ne_zero_of_mul (hu ▸ hf)
  by_cases hz : d.natDegree = 0
  · have hc : d = C (d.coeff 0) := eq_C_of_natDegree_eq_zero hz
    have hc' : d.coeff 0 ≠ 0 := fun he => hd (by rw [hc,he,map_zero])
    refine ⟨EuclideanDomain.gcdB f g * C ((d.coeff 0)⁻¹), ?_⟩
    intro R _ _ φ hf' _
    have he : φ d = φ g * φ (EuclideanDomain.gcdB f g) := by
      rw [show d = _ from EuclideanDomain.gcd_eq_gcd_ab f g,
        map_add,map_mul,map_mul,hf',zero_mul,zero_add]
    rw [map_mul,← mul_assoc,← he,← map_mul]
    have hunit : d * C ((d.coeff 0)⁻¹) = 1 := by
      nth_rw 1 [hc]
      rw [← map_mul,mul_inv_cancel₀ hc',map_one]
    rw [hunit,map_one]
  · have hlt : u.natDegree < f.natDegree := by
      have he : f.natDegree = d.natDegree + u.natDegree := by rw [hu,natDegree_mul hd hu']
      omega
    obtain ⟨v,hv⟩ := inverse_on_roots g u hu'
    refine ⟨v,?_⟩
    intro R _ _ φ hf' hg
    have hd' : φ d ≠ 0 := by
      intro he
      exact hg (zero_dvd_iff.mp (he ▸ map_dvd φ (show d ∣ g from EuclideanDomain.gcd_dvd_right f g)))
    rw [hu,map_mul] at hf'
    exact hv R φ ((mul_eq_zero.mp hf').resolve_left hd') hg
termination_by f.natDegree

private theorem reduce_denominators (v : ℚ[X]) :
    ∃ (b : ℤ) (u : ℤ[X]), b ≠ 0 ∧ u.map (algebraMap ℤ ℚ) = C (b:ℚ) * v := by
  obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec ℤ⁰ v
  refine ⟨b,_,mem_nonZeroDivisors_iff_ne_zero.mp hb, he.trans ?_⟩
  simp

theorem fixed_nonzero_divisor {h : ℤ[X]} (hh : h ≠ 0) (g : ℤ[X]) :
    ∃ b : ℤ, b ≠ 0 ∧ ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R]
      (φ : ℤ[X] →+* R), φ h = 0 → φ g ≠ 0 → φ g ∣ (b:R) := by
  let ι := algebraMap ℤ ℚ
  have hh' : h.map ι ≠ 0 := by
    intro he
    apply hh
    apply Polynomial.map_injective ι (IsFractionRing.injective ℤ ℚ)
    simpa using he
  obtain ⟨v,hv⟩ := inverse_on_roots (g.map ι) (h.map ι) hh'
  obtain ⟨b,u,hb,hu⟩ := reduce_denominators v
  refine ⟨b,hb,?_⟩
  intro R _ _ _ φ hφ hφ'
  let K := FractionRing R
  let j := algebraMap R K
  let ψ : ℚ[X] →+* K := eval₂RingHom (algebraMap ℚ K) (j (φ X))
  have hψ : ψ.comp (mapRingHom ι) = j.comp φ := by
    ext
    all_goals simp [ψ]
  have he (f : ℤ[X]) : ψ (f.map ι) = j (φ f) := DFunLike.congr_fun hψ f
  have hj : Function.Injective j := IsFractionRing.injective R K
  have h1 := hv K ψ (by rw [he,hφ,map_zero])
    (by rw [he]; exact fun hzero => hφ' (hj (hzero.trans (map_zero j).symm)))
  rw [he] at h1
  refine ⟨φ u, hj ?_⟩
  change u.map ι = _ at hu
  rw [map_mul,← he u,hu,map_mul,mul_left_comm _ _ (ψ v),h1,mul_one]
  change j (b:R) = eval₂ (algebraMap ℚ K) _ (C (b:ℚ))
  rw [eval₂_C]
  simp

end GroupIntersective
