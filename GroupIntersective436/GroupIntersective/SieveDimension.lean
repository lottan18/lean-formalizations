import GroupIntersective.EventProducts

/-! The uniform bound (A.1) supplies the product estimate on
arbitrary subintervals of the sieving primes. -/
noncomputable section
open Finset Real
open scoped Classical
namespace GroupIntersective.Sieve

theorem sieve_euler_inv {κ A : ℝ} {g : ℕ → ℝ}
    (hg : ∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p < 1)
    (hDim : ∀ y, Dimension g κ A y)
    {w y : ℝ} (hw : 2 ≤ w) (hwy : w ≤ y) :
    (∏ p ∈ below y \ below w, (1-g p)⁻¹) ≤ A * (log y / log w)^κ := by
  have hs : below w ⊆ below y := by
    intro p hp
    obtain ⟨hp,hpw⟩ := mem_below.mp hp
    exact mem_below.mpr ⟨hp,hpw.trans_le hwy⟩
  have hpos (t : ℝ) : 0 < V g t :=
    prod_pos fun p hp => sub_pos.mpr (hg p (mem_below.mp hp).1).2
  rw [prod_inv_distrib]
  apply le_of_mul_le_mul_right _ (hpos y)
  refine le_trans ?_ (hDim y w hw hwy)
  have he : 0 < ∏ p ∈ below y \ below w, (1 - g p) :=
    prod_pos fun p hp => sub_pos.mpr (hg p (mem_below.mp (mem_sdiff.mp hp).1).1).2
  unfold V
  rw [← prod_sdiff (f:=fun p => 1 - g p) hs, inv_mul_cancel_left₀ he.ne']

theorem primeMass_dimension {κ A : ℝ} (hk : 1 ≤ κ) (hA : 1 ≤ A) (z : ℝ) {g : ℕ → ℝ}
    (hg : ∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p < 1)
    (hDim : ∀ y, Dimension g κ A y) :
    Nat.IsOneSidedSieveDimension (primeProduct z) (primeMass g) κ A := by
  refine ⟨by linarith, hA, primeMass_multiplicative g z, ?_, ?_⟩
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    rw [primeMass_prime g hp']
    exact hg p hp'
  intro w y hw hwy
  rw [primeProduct_factors]
  let I := (below z).filter fun p : ℕ => w ≤ (p:ℝ) ∧ (p:ℝ) < y
  have hs : I ⊆ below y \ below w := by
    intro p hp
    obtain ⟨hp,hpw,hpy⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨mem_below.mpr ⟨(mem_below.mp hp).1,hpy⟩,
      fun h => not_lt_of_ge hpw (mem_below.mp h).2⟩
  trans ∏ p ∈ I, (1 - g p)⁻¹
  · apply le_of_eq
    apply prod_congr rfl
    intro p hp
    rw [primeMass_prime g (mem_below.mp (mem_filter.mp hp).1).1]
  refine le_trans (prod_le_prod_of_subset_of_one_le₀ hs ?_ ?_) (sieve_euler_inv hg hDim hw hwy)
  · intro p hp
    exact inv_nonneg.mpr (sub_nonneg.mpr (hg p (mem_below.mp (mem_filter.mp hp).1).1).2.le)
  · intro p hp _
    obtain ⟨hg0,hg1⟩ := hg p (mem_below.mp (mem_sdiff.mp hp).1).1
    exact (one_le_inv₀ (sub_pos.mpr hg1)).mpr (sub_le_self _ hg0)

/-- Replace the stronger superexponential remainder by the one used in A.1. -/
theorem sieve_exp_loss {s : ℝ} (hs : 1 ≤ s) :
    s ^ (-s/2) ≤ exp (exp 2) * exp (-s) := by
  have hs0 := zero_lt_one.trans_le hs
  rw [← Real.exp_add]
  by_cases h : s ≤ exp 2
  · exact (Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith)).trans
      (Real.one_le_exp_iff.mpr (by linarith))
  · rw [Real.rpow_def_of_pos hs0, Real.exp_le_exp]
    have hl := (Real.le_log_iff_exp_le hs0).mpr (le_of_not_ge h)
    nlinarith [Real.exp_pos 2]
end GroupIntersective.Sieve
