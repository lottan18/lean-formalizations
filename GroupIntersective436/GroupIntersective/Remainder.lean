import GroupIntersective.ClassCount

/-! Appendix A, the squarefree remainder sum before (A.4). -/
noncomputable section
open Finset Polynomial Real
open scoped Classical
namespace GroupIntersective.Sieve

private theorem sum_to_product {D : ℝ} (hD : 2 ≤ D) (k : ℕ) :
    ∑ d ∈ squarefreeUpTo D, (k:ℝ)^d.primeFactors.card ≤
      D * ∏ p ∈ smallPrimes D, (1 + (k:ℝ)/p) := by
  have hD0 : 0 ≤ D := by linarith
  have hsub : (squarefreeUpTo D).image Nat.primeFactors ⊆ (smallPrimes D).powerset := by
    intro s hs
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
    have hle := (mem_Icc.mp (mem_filter.mp hd).1).2
    refine mem_powerset.mpr fun p hp => mem_smallPrimes.mpr ⟨Nat.prime_of_mem_primeFactors hp,?_⟩
    exact (Nat.le_floor_iff hD0).mp ((Nat.le_of_mem_primeFactors hp).trans hle)
  have hinj : Set.InjOn Nat.primeFactors ↑(squarefreeUpTo D) := by
    intro d hd d' hd' he
    exact (Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2).symm.trans
      ((congrArg (fun s => ∏ p ∈ s, p) he).trans
        (Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd').2))
  rw [prod_one_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => prod_nonneg fun _ _ => by positivity)) hD0)
  rw [sum_image hinj,mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨hd1,hsq⟩ := mem_filter.mp hd
  obtain ⟨h1,h2⟩ := mem_Icc.mp hd1
  have hle := (Nat.le_floor_iff hD0).mp h2
  have hd0 : (0:ℝ) < d := by exact_mod_cast h1
  have he : ∏ p ∈ d.primeFactors, (p:ℝ) = d := by
    simpa only [Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hsq)
  rw [prod_div_distrib,prod_const,he,← mul_div_assoc,le_div_iff₀ hd0,mul_comm _ (d:ℝ)]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

private theorem product_upper {D : ℝ} (hD : 2 ≤ D) (k : ℕ) :
    ∏ p ∈ smallPrimes D, (1 + (k:ℝ)/p) ≤ (mertensConstant * log D)^k := by
  have hp : ∀ p ∈ smallPrimes D, 0 < 1 - (p:ℝ)⁻¹ :=
    fun p h => by linarith [inv_prime_le_half (mem_smallPrimes.mp h).1]
  apply le_trans _ (pow_le_pow_left₀ (prod_nonneg fun p h => (inv_pos.mpr (hp p h)).le)
    (mertens_upper hD) k)
  rw [← prod_pow]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p h
  rw [div_eq_mul_inv]
  apply (one_add_mul_le_pow (by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p)] :
    (-2:ℝ) ≤ (p:ℝ)⁻¹) k).trans
  apply pow_le_pow_left₀ (by positivity)
  rw [← one_div (1 - (p:ℝ)⁻¹),le_div_iff₀ (hp p h)]
  nlinarith [sq_nonneg ((p:ℝ)⁻¹)]

theorem squarefree_sum {D : ℝ} (hD : 2 ≤ D) (k : ℕ) :
    ∑ d ∈ squarefreeUpTo D, (k:ℝ)^d.primeFactors.card ≤
      D * (mertensConstant * log D)^k :=
  (sum_to_product hD k).trans (mul_le_mul_of_nonneg_left (product_upper hD k) (by linarith))

def remainder (f : ℤ[X]) (U : ℝ) (q : ℕ) (b : ℤ) (v u : ℝ) (d : ℕ) : ℝ :=
  (((spanI v u).filter (joint (E f U q b) d)).card:ℝ) - (u-v) * primeMass (g f U q) d

theorem sum_remainder {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree) :
    ∃ R : ℝ, 0 < R ∧ ∀ ℓ : ℕ, 0 < ℓ → ∀ (U : ℝ) (q : ℕ), Complete (auxiliary hi ℓ) U q →
      ∀ (b : ℤ) (v u D : ℝ), v ≤ u → 2 ≤ D →
      ∑ d ∈ squarefreeUpTo D, |remainder (auxiliary hi ℓ) U q b v u d| ≤
        R * (D * (mertensConstant * log D)^(h.natDegree-1)) := by
  obtain ⟨R,hR,hj⟩ := J_bound hi hk
  refine ⟨R,by positivity,?_⟩
  intro ℓ hℓ U q hcomp b v u D hvu hD
  apply le_trans _ (mul_le_mul_of_nonneg_left (squarefree_sum hD _) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  apply (equation_A_3 hcomp b d hvu).trans
  exact_mod_cast hj ℓ hℓ d.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)

end GroupIntersective.Sieve
