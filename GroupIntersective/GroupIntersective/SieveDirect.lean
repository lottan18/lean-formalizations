import GroupIntersective.SieveDimension

/-! Appendix A, Lemma A.1 as used in the group-intersective argument.
Credit for the fundamental lemma of the beta sieve belongs to Google
DeepMind, PaperLib, NumberTheory/Sieve/FundamentalLemma.lean. Here the
error sum runs over all squarefree d ≤ D, including d = 1. -/
noncomputable section
open Finset Real
open scoped Classical
namespace GroupIntersective.Sieve

theorem divisor_remainder {D z X : ℝ} (g : ℕ → ℝ) (E : ℕ → Set ℤ)
    (I : Finset ℤ) (a : ℤ → ℝ) (r : ℕ → ℝ)
    (hr : ∀ d ∈ squarefreeUpTo D,
      (∑ n ∈ I with joint E d n, a n) = X * primeMass g d + r d) :
    (∑ d ∈ (primeProduct z).divisors.filter (fun d : ℕ => (d:ℝ) ≤ D),
      |(∑ n ∈ I with d ∣ eventProduct E z n, a n) - primeMass g d * X|)
      ≤ ∑ d ∈ squarefreeUpTo D, |r d| := by
  have hs : (primeProduct z).divisors.filter (fun d : ℕ => (d:ℝ) ≤ D) ⊆ squarefreeUpTo D := by
    intro d hd
    obtain ⟨hd,hD⟩ := mem_filter.mp hd
    have hsq := (primeProduct_sq z).squarefree_of_dvd (Nat.mem_divisors.mp hd).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsq.ne_zero, Nat.le_floor hD⟩,hsq⟩
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => abs_nonneg (r d)))
  intro d hd
  have he := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  have hf : I.filter (fun n => d ∣ eventProduct E z n) = I.filter (joint E d) :=
    filter_congr fun n _ => eventProduct_joint E z n he
  rw [hf, hr d (hs hd), mul_comm (primeMass g d) X, add_sub_cancel_left]

theorem sieve_small_cutoff {D z X : ℝ} (hz : z < 2) (hD : 1 ≤ D)
    (g : ℕ → ℝ) (E : ℕ → Set ℤ) (I : Finset ℤ) (a : ℤ → ℝ) (r : ℕ → ℝ)
    (hr : ∀ d ∈ squarefreeUpTo D,
      (∑ n ∈ I with joint E d n, a n) = X * primeMass g d + r d) :
    |(∑ n ∈ I with sifted E z n, a n) - X * V g z| ≤ ∑ d ∈ squarefreeUpTo D, |r d| := by
  have h1 : 1 ∈ squarefreeUpTo D :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa using hD)⟩,squarefree_one⟩
  have hem : below z = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hp,hpz⟩ := mem_below.mp hp
    have : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have ht := hr 1 h1
  simp [joint,primeMass] at ht
  simp [sifted,hem,V,ht]
  exact single_le_sum (f:=fun d => |r d|) (fun d _ => abs_nonneg _) h1

theorem fundamentalLemma : FundamentalLemma := by
  intro κ A hk hA
  obtain ⟨C,hC,hsieve⟩ := Finset.exists_abs_siftedSum_sub_le_rpow (ι:=ℤ)
    (zero_lt_one.trans_le hk) hA
  let B := max 1 (C * exp (exp 2))
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B,zero_lt_one.trans_le hB,?_⟩
  intro s D z g E I a X r hs hD hz hg hDim ha hX hr
  have hV : 0 < V g z := prod_pos fun p hp =>
    sub_pos.mpr (hg p (mem_below.mp hp).1).2
  have hR : 0 ≤ ∑ d ∈ squarefreeUpTo D, |r d| := sum_nonneg fun _ _ => abs_nonneg _
  rw [mul_add]
  have herr := le_mul_of_one_le_left hR hB
  by_cases hz2 : 2 ≤ z
  · have hpow : z ^ s = D := by
      rw [hz,one_div,Real.rpow_inv_rpow (by linarith) (by linarith)]
    have ht := hsieve I (primeProduct z) (primeProduct_sq z) a (eventProduct E z)
      (primeMass g) ha X z hX.le hz2 (primeMass_dimension hk hA z hg hDim)
      (fun p hp => (mem_below.mp (primeProduct_factors z ▸ hp)).2.le) s hs
    have hf : I.siftedSum a (fun n => (eventProduct E z n).gcd (primeProduct z)) =
        ∑ n ∈ I with sifted E z n, a n := by
      simp only [Finset.siftedSum,eventProduct_sifted]
    have he : ∏ p ∈ (primeProduct z).primeFactors, (1 - primeMass g p) = V g z := by
      rw [primeProduct_factors,V]
      exact prod_congr rfl fun p hp => by rw [primeMass_prime g (mem_below.mp hp).1]
    rw [hf, he, hpow] at ht
    refine ht.trans (add_le_add ?_ ((divisor_remainder g E I a r hr).trans herr))
    calc
      _ ≤ C * (exp (exp 2) * exp (-s)) * X * V g z := by
        gcongr
        exact sieve_exp_loss hs
      _ = C * exp (exp 2) * (exp (-s) * X * V g z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · exact (sieve_small_cutoff (lt_of_not_ge hz2) hD g E I a r hr).trans
      (herr.trans (le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans hB) (by positivity))))
end GroupIntersective.Sieve
