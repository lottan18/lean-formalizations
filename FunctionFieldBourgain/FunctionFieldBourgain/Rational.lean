import FunctionFieldBourgain.Arxiv

/-! # Rational frequencies and the Gauss sum in arXiv Corollary C.3

The least denominator of the vector (a₁/h,…,aₖ/h) is h when the joint
gcd is one. We check this using the residue pairing, so the corollary
can be applied directly with a polynomial tuple and common denominator.
-/
noncomputable section
namespace FunctionFieldBourgain.Arxiv
open Polynomial Finset Filter Topology
open scoped Classical ENNReal
variable {F : Type*} [Field F] {ι : Type} [Fintype ι] {h a d : F[X]}

/-- Testing the residue on multiples of d detects divisibility by h. -/
theorem kills_frac (hh : h.Monic) : Kills d (frac a h) ↔ h ∣ d*a := by
  constructor
  · intro hk
    apply (modByMonic_eq_zero_iff_dvd hh).mp
    let b := (d*a) %ₘ h
    change b = 0
    by_contra hb
    have hlt : b.natDegree < h.natDegree := by
      have hlt : b.degree < h.degree := degree_modByMonic_lt (d*a) hh
      rw [degree_eq_natDegree hb,degree_eq_natDegree hh.ne_zero] at hlt
      exact WithBot.coe_lt_coe.mp hlt
    let j := h.natDegree-1-b.natDegree
    have hj : b.natDegree + j = h.natDegree-1 := Nat.add_sub_of_le (by omega)
    have hdeg : (b * X^j).degree < h.degree := by
      rw [degree_eq_natDegree (mul_ne_zero hb (pow_ne_zero _ X_ne_zero)),
        degree_eq_natDegree hh.ne_zero,natDegree_mul_X_pow j hb,hj]
      exact WithBot.coe_lt_coe.mpr (show h.natDegree-1 < h.natDegree by omega)
    have he : (d*X^j*a) %ₘ h = b*X^j := by
      refine (modByMonic_eq_of_dvd_sub hh ?_).trans ((modByMonic_eq_self_iff hh).mpr hdeg)
      rw [mul_right_comm,← sub_mul]
      apply dvd_mul_of_dvd_left
      exact ⟨_,sub_eq_iff_eq_add'.mpr (modByMonic_add_div (d*a) h).symm⟩
    have hz := hk (d * X^j) (dvd_mul_right _ _)
    change ((d * X^j * a) %ₘ h).coeff (h.natDegree-1) = 0 at hz
    rw [he,← hj,coeff_mul_X_pow,coeff_natDegree] at hz
    exact leadingCoeff_ne_zero.mpr hb hz
  · intro hd y hy
    change ((y*a) %ₘ h).coeff _ = 0
    rw [(modByMonic_eq_zero_iff_dvd hh).mpr (dvd_trans hd (mul_dvd_mul_right hy _))]
    simp

theorem height_frac (hh : h.Monic) (a : ι → F[X]) (hc : IsCoprime h (univ.gcd a)) :
    Height (fun i => frac (a i) h) h.natDegree := by
  refine ⟨⟨h,hh,rfl,fun i _ hx => frac_multiple hh (a i) hx⟩,?_⟩
  intro d hd hD
  have hv : h ∣ univ.gcd (fun i => d * a i) :=
    Finset.dvd_gcd fun i _ => (kills_frac hh).mp (hD i)
  rw [Finset.gcd_mul_left,hd.normalize_eq_self] at hv
  exact natDegree_le_of_dvd (hc.dvd_of_dvd_mul_right hv) hd.ne_zero

variable [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p] {r : ι → ℕ}

/-- Put the geometric decay rate in the form q^(−γ). -/
theorem decay_rate (F : Type*) [Field F] [Fintype F] {z : ℝ≥0∞} (hz : z < 1) :
    ∃ γ : ℝ, 0 < γ ∧ z ≤ threshold F γ := by
  have hq : 0 < (Fintype.card F:ℝ) := by positivity
  have hc : Continuous (threshold F) := by
    have he : threshold F = (fun x : ℝ => ENNReal.ofReal ((Fintype.card F : ℝ)^(-x))) := by
      funext x
      rw [← ENNReal.ofReal_rpow_of_pos hq,ENNReal.ofReal_natCast]
      rfl
    rw [he]
    exact ENNReal.continuous_ofReal.comp ((Real.continuous_const_rpow hq.ne').comp continuous_neg)
  have h0 : z < threshold F 0 := by simpa [threshold] using hz
  have hw : ∀ᶠ x in 𝓝[>] (0:ℝ), z < threshold F x :=
    hc.continuousWithinAt.eventually (lt_mem_nhds h0)
  obtain ⟨γ,hγ,h⟩ := (eventually_mem_nhdsWithin.and hw).exists
  exact ⟨γ,hγ,h.le⟩

/-- The function Λ in the paper. -/
def gauss (r : ι → ℕ) (a : ι → F[X]) (h : F[X]) : ℂ :=
  weyl r h.natDegree (fun i => frac (a i) h)

/-- Corollary C.3 (C.4 in the December draft), with gcd(a₁,…,aₖ,h) = 1. -/
theorem corollary_C_3 (F : Type*) [Field F] [Fintype F] [CharP F p]
    (hi : Function.Injective r) (hr : ∀ i, 0 < r i) (hp : ∀ i, p.Coprime (r i)) :
    ∃ (B : ℝ≥0∞) (γ : ℝ), B ≠ ∞ ∧ 0 < γ ∧
      ∀ h : F[X], h.Monic → ∀ a : ι → F[X], IsCoprime h (univ.gcd a) →
        ‖gauss r a h‖ₑ ≤ B * threshold F (γ*h.natDegree) := by
  obtain ⟨_,_,_,_,B,z,_,_,_,_,hB,hz,_,_,hg⟩ :=
    Unconditional.number_theory F p _ r hi hr hp
  obtain ⟨γ,hγ,hγ'⟩ := decay_rate F hz
  refine ⟨B,γ,hB,hγ,fun h hh a hc => ?_⟩
  rw [threshold_pow]
  exact (hg _ _ (mem_centers.mpr (height_frac hh a hc))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left' hγ' _) (by positivity))

end FunctionFieldBourgain.Arxiv
