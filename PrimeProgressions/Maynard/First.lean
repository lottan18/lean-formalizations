import Maynard.Cap
import PrimeGapsTheory.Sieve.S1.FromY
import PrimeGapsTheory.Sieve.Sums

/-!
# Uniform upper bound for the first Maynard sieve moment

Dropping the diagonal coprimality restriction separates the majorant
into a product of reciprocal totient sums. The error in Maynard's first
moment estimate is uniform in the coefficients and the valid residue.
-/

open Finset Filter Real PrimeGaps PrimeGaps.MaynardOffDiagonal GPYSieveS1
open scoped Classical
noncomputable section
namespace Progressions.Twins

variable {k W R N : ℕ}

private theorem first_diagonal {y : (Fin k → ℕ) →₀ ℝ}
    (hy : y.HasPermissibleSupport R W) (hr : R ≤ N)
    (P : (Fin k → ℕ) → Prop) [DecidablePred P] :
    (∑' u, if P u then y u ^ 2 / ∏ i, ((u i).totient : ℝ) else 0)
      ≤ y.maxRealAbs ^ 2 * (sumA W N) ^ k := by
  let S (_ : Fin k) := Sset W N
  have hs : ∀ u ∉ Fintype.piFinset S, y u = 0 := by
    intro u hu
    by_contra h
    exact hu (Fintype.mem_piFinset.mpr
      (permissible_Sset hy hr (Finsupp.mem_support_iff.mpr h)))
  rw [tsum_eq_sum (s := Fintype.piFinset S) (fun u hu => by simp [hs u hu])]
  have e : (sumA W N)^k = ∏ i, ∑ n ∈ S i, 1 / (n.totient : ℝ) := by
    simp [S, sumA]
  rw [e, prod_univ_sum S (fun _ n => 1 / (n.totient : ℝ)), mul_sum]
  refine sum_le_sum (fun u _ => ?_)
  rw [prod_div_distrib,prod_const_one,← mul_div_assoc,mul_one]
  split
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← sq_abs (y u)]
    exact pow_le_pow_left₀ (abs_nonneg _) Finsupp.le_maxRealAbs 2
  · positivity

private theorem first_error (k : ℕ) {E Y a t b f D : ℝ} (hE : 0 < E)
    (ht : 1 ≤ t) (hw : 0 < b) (hf : 0 ≤ f) (hD : 1 ≤ D)
    (ha : 0 < a) (ha' : a ≤ 1) :
    E * Y ^ 2 * f ^ k * t * log (t ^ a) ^ k / (b ^ (k+1) * D) ≤
      E * Y ^ 2 * (t / b * (f / b * log t) ^ k) := by
  have ht' : 0 < t := by linarith
  have hl := log_nonneg ht
  rw [log_rpow ht' a, ← div_div]
  apply le_trans (div_le_self (by positivity) hD)
  calc
    _ ≤ E * Y ^ 2 * f ^ k * t * log t ^ k / b ^ (k+1) := by
      have hx : a * log t ≤ log t := mul_le_of_le_one_left hl ha'
      gcongr
    _ = _ := by
      rw [mul_pow (f / b),div_pow,pow_succ]
      field_simp
      ring

private theorem first_eq_integer_sum (h : Fin k → ℕ) (lam : (Fin k → ℕ) → ℝ)
    (N : ℕ) (v : ZMod (sieveModulus N)) :
    S₁ h lam N v = S1 h lam N (sieveModulus N) v.val := by
  have : NeZero (sieveModulus N) := ⟨W_pos.ne'⟩
  have hmod (n : ℕ) :
      (n : ZMod (sieveModulus N)) = v ↔
        (n : ℤ) % sieveModulus N = (v.val : ℤ) % sieveModulus N := by
    rw [← Int.natCast_mod, ← Int.natCast_mod, Nat.cast_inj,
      Nat.mod_eq_of_lt v.val_lt, ← ZMod.val_natCast, (ZMod.val_injective _).eq_iff]
  have hf : ⌊2 * (N : ℝ)⌋ = ((2 * N : ℕ) : ℤ) := by
    rw [← Int.floor_natCast (R := ℝ) (2 * N)]
    push_cast
    rfl
  rw [S₁, S1, Int.floor_natCast, hf]
  apply sum_nbij' (fun n : ℕ => (n : ℤ)) Int.toNat
  · intro n hn
    obtain ⟨hm,hv⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨by rw [mem_Ioc]; exact_mod_cast mem_Ioc.mp hm,(hmod n).mp hv⟩
  · intro n hn
    obtain ⟨hm,hv⟩ := mem_filter.mp hn
    rw [mem_Ioc] at hm
    refine mem_filter.mpr ⟨mem_Ioc.mpr (by omega),(hmod _).mpr ?_⟩
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ n)]
  · intros; simp
  · intro n hn
    have := mem_Ioc.mp (mem_filter.mp hn).1
    exact Int.toNat_of_nonneg (by omega)
  intro n hn
  have hpos := (mem_Ioc.mp (mem_filter.mp hn).1).1
  unfold PrimeGaps.weight wVal innerDivSum
  congr 1
  let D := Fintype.piFinset (fun i => (n + h i).divisors)
  have hmem (d : Fin k → ℕ) : d ∈ D ↔
      (∀ i, 1 ≤ d i) ∧ ∀ i, (d i : ℤ) ∣ (n : ℤ) + h i := by
    rw [show d ∈ D ↔ _ from Fintype.mem_piFinset]
    refine ⟨fun hd => ⟨fun i => Nat.pos_of_mem_divisors (hd i), fun i => ?_⟩,
      fun hd i => Nat.mem_divisors.mpr ⟨?_, by omega⟩⟩
    · exact_mod_cast (Nat.mem_divisors.mp (hd i)).1
    · exact_mod_cast hd.2 i
  rw [tsum_eq_sum (s := D) (fun d hd => if_neg (mt (hmem d).mpr hd))]
  exact sum_congr rfl fun d hd => (if_pos ((hmem d).mp hd)).symm

/-- Uniform first moment on each valid residue class, with the truncation
parameter given directly by the exponent of the sieve level. -/
theorem maynard_first_upper (hk : 2 ≤ k) (h : Fin k → ℕ) (hadm : IsAdmissible h)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lam : (Fin k → ℕ) →₀ ℝ,
        lam.HasPermissibleSupport ⌊(N : ℝ)^a⌋₊ (sieveModulus N) →
      ∀ v : ZMod (sieveModulus N),
        (∀ i, ((v.val : ℤ) + h i).gcd (sieveModulus N) = 1) →
        S₁ h lam N v ≤ C * (lToY lam).maxRealAbs ^ 2 *
          ((N : ℝ) / sieveModulus N *
            (((sieveModulus N).totient : ℝ) / sieveModulus N * log N)^k) := by
  obtain ⟨A,hA,hsum⟩ := sumA_sieve_modulus
  let θ := 1 / 2 + a
  let δ := θ / 2 - a
  obtain ⟨E,hE,N₀,happrox⟩ := lem_S1_from_y hk h hadm θ δ
    (by unfold θ; constructor <;> linarith) (by unfold δ θ; constructor <;> linarith)
  have ht (N : ℕ) : sieveTruncation N δ θ = (N : ℝ)^a := by
    simp [sieveTruncation, δ]
  simp_rw [ht] at happrox
  refine ⟨E + A^k, by positivity, ?_⟩
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hsum, hn.eventually (eventually_ge_atTop N₀),
    hn.eventually (eventually_ge_atTop 1),
    (D0_tendsto_atTop.comp hn).eventually (eventually_ge_atTop 1)] with N hs hN hN' hD
  intro lam hlam v hv
  have hw : 0 < (sieveModulus N : ℝ) := Nat.cast_pos.mpr W_pos
  have : NeZero (sieveModulus N) := ⟨W_pos.ne'⟩
  rw [first_eq_integer_sum]
  have hv' : V0Valid h (sieveModulus N) v.val :=
    ⟨v.val_lt,fun i => Int.isCoprime_iff_gcd_eq_one.mpr (hv i)⟩
  have hx := happrox N hN lam hlam v.val hv'
  have ha₁ : a ≤ 1 := by linarith
  have hR := Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hN' ha₁)
  have hm := first_diagonal hlam.lToY hR
    (fun u => (∀ i, 1 ≤ u i) ∧ LemS1RestrictSij.RestrictedCoprime u (fun _ _ => 1))
  have hsa : 0 ≤ sumA (sieveModulus N) N := by
    unfold sumA
    exact sum_nonneg fun _ _ => by positivity
  have hdiag := hm.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsa hs k) (sq_nonneg _))
  have he := first_error k (Y := (lToY lam).maxRealAbs) hE hN' hw
    (Nat.cast_nonneg (sieveModulus N).totient) hD ha ha₁
  apply le_trans (sub_le_iff_le_add.mp ((abs_le.mp hx).2.trans he))
  apply le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hdiag (by positivity)))
  exact le_of_eq (by rw [mul_pow A]; ring)

end Progressions.Twins
