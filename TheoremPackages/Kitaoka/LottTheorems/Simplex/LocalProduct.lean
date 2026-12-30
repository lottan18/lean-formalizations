import LottTheorems.Simplex.LocalInversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Outside the finite discriminant support the local density is its
first residue count. In every nonconstant Fourier term the polar image
has at least p elements. Reserving two powers of that cardinality gives
a summable error, while the residual matrix moment is uniformly bounded
by the estimate used in Lemma 8.4. -/
namespace LottTheorems.Simplex
noncomputable section
open Matrix Finset Filter Topology
open scoped Classical ComplexConjugate
variable {k d p : ℕ}
namespace LocalGram

theorem image_card_ge_prime [Fact p.Prime] {M : Sym k (ZMod p)} (hm : M ≠ 0) :
    p ≤ matrixImageCard M := by
  obtain ⟨i,j,hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! h
    exact hm (Matrix.ext h)
  let f : ZMod p → Set.range M.mulVec := fun a =>
    ⟨a • M.col j,a • Pi.single j 1,by rw [Matrix.mulVec_smul,Matrix.mulVec_single_one]⟩
  have hf : Function.Injective f := by
    intro a b he
    have h : a * M i j = b * M i j := congrArg (fun y => y.val i) he
    exact mul_right_cancel₀ hij h
  unfold matrixImageCard
  simpa only [Nat.card_zmod] using Nat.card_le_card_of_injective f hf

theorem nonconstant_bound [Fact p.Prime] (hp : p ≠ 2) (G : Sym k (ZMod p)) (d : ℕ)
    (F : Upper k → ZMod p) (hF : F ≠ 0) :
    ‖term G d F‖ ≤ ((p:ℝ)^2)⁻¹ * matrixWeight ((d:ℝ)/2-2) (polar F) := by
  have hm : polar F ≠ 0 := fun h => hF (polar_inj hp (h.trans polar_zero.symm))
  have hi : (p:ℝ) ≤ matrixImageCard (polar F) := by exact_mod_cast image_card_ge_prime hm
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hM : 0 < (matrixImageCard (polar F):ℝ) := hpp.trans_le hi
  rw [term,norm_mul,RCLike.norm_conj,dotChar,char_norm,one_mul,norm_pow]
  apply (oneColumn_pow F d).trans
  let x : ℝ := matrixImageCard (polar F)
  have he : matrixWeight ((d:ℝ)/2) (polar F) =
      (x^2)⁻¹ * matrixWeight ((d:ℝ)/2-2) (polar F) := by
    rw [matrixWeight,matrixWeight]
    change x ^ (-((d:ℝ)/2)) = (x^2)⁻¹ * x ^ (-((d:ℝ)/2-2))
    rw [← Real.rpow_two,← Real.rpow_neg hM.le,← Real.rpow_add hM]
    congr 1
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (matrixWeight_nonneg _ _)
  simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hpp 2) (pow_le_pow_left₀ hpp.le hi 2)

theorem error_first (Δ : Fin (k+1) → Point d) (n : ℕ) (q : Nat.Primes) (hp : q.val ≠ 2)
    [Fact q.val.Prime] :
    ‖normalizedGramCount Δ n q 1 - 1‖ ≤ ((q.val:ℝ)^2)⁻¹ *
      matrixMoment (ZMod q.val) k k ((d:ℝ)/2-2) := by
  let G := gramTarget Δ n q.val
  let S := (univ : Finset (Upper k → ZMod q.val)).erase 0
  have hs : (normalizedGramCount Δ n q 1 : ℂ) - 1 = ∑ F ∈ S, term G d F := by
    rw [normalized_first]
    have h := Finset.sum_erase_add univ (term G d) (mem_univ 0)
    rw [term_zero] at h
    exact sub_eq_of_eq_add h.symm
  rw [← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_one,hs]
  apply (norm_sum_le _ _).trans
  apply le_trans (Finset.sum_le_sum fun F hF => nonconstant_bound hp G d F (mem_erase.mp hF).1)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.sum_image (polar_inj hp).injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun M _ _ => matrixWeight_nonneg _ _

theorem localFactor_summable {Δ : Fin (k+1) → Point d} (hne : Nondegenerate Δ)
    (hd : 4*k+8 ≤ d) {n : ℕ} (hn : 0 < n) :
    Summable (fun q : Nat.Primes => localFactor Δ n q - 1) := by
  have hd' : (4:ℝ)*k+8 ≤ d := by exact_mod_cast hd
  obtain ⟨C,hC,hbound⟩ := matrixMoment_primePower_bounded k k ((d:ℝ)/2-2) (by linarith)
  have hs : Summable (fun q : Nat.Primes => ((q.val:ℝ)^2)⁻¹ * C) :=
    ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective
      Nat.Primes.coe_nat_injective).mul_right C
  apply Summable.of_norm_bounded_eventually hs
  have he : ∀ᶠ q : Nat.Primes in cofinite, max 2 (discriminant Δ n) < q.val := by
    apply Filter.eventually_cofinite.mpr
    exact ((Set.finite_Iic (max 2 (discriminant Δ n))).preimage
      Nat.Primes.coe_nat_injective.injOn).subset fun q h => le_of_not_gt h
  filter_upwards [he] with q hq
  have : Fact q.val.Prime := ⟨q.property⟩
  have hp : q.val ≠ 2 := ((le_max_left _ _).trans_lt hq).ne'
  have hnd : ¬ q.val ∣ discriminant Δ n :=
    fun h => (not_le.mpr ((le_max_right _ _).trans_lt hq))
      (Nat.le_of_dvd (discriminant_pos hne hn) h)
  rw [localFactor_good q hnd]
  apply (error_first Δ n q hp).trans
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hmeq (a b : ℕ) [NeZero a] [NeZero b] (he : a=b) :
      matrixMoment (ZMod a) k k ((d:ℝ)/2-2) = matrixMoment (ZMod b) k k ((d:ℝ)/2-2) := by
    subst a
    rfl
  rw [hmeq _ _ (pow_one q.val).symm]
  exact hbound q.val 1

theorem localFactor_multipliable {Δ : Fin (k+1) → Point d} (hne : Nondegenerate Δ)
    (hd : 4*k+8 ≤ d) {n : ℕ} (hn : 0 < n) : Multipliable (localFactor Δ n) := by
  simpa only [add_sub_cancel] using
    Real.multipliable_one_add_of_summable (localFactor_summable hne hd hn)

end LocalGram

/-- The Gram densities used by the simplex argument, constructed directly
from finite congruence counts, with both limits proved. -/
def gramLocalDensities {Δ : Fin (k+1) → Point d} (hne : Nondegenerate Δ) (hd : 4*k+8 ≤ d) :
    GramLocalDensities Δ where
  atPrime := LocalGram.localFactor Δ
  product := fun n => ∏' q, LocalGram.localFactor Δ n q
  levelLimit := fun _ hn q => LocalGram.levelLimit hne hn q
  primeProduct := fun _ hn => (LocalGram.localFactor_multipliable hne hd hn).hasProd

end
end LottTheorems.Simplex
