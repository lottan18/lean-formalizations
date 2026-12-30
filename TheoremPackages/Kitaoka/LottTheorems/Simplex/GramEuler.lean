import LottTheorems.Simplex.GramRegular
import LottTheorems.Simplex.BinaryGeneral
import LottTheorems.Simplex.StandardShape

/-! The Euler product in the lower bound for the standard sum of squares.
Finite good-prime products dominate a telescoping product over all integers.
We only use convergence to pass the estimates to the limits. -/
namespace LottTheorems.Simplex
open Filter Finset
noncomputable section
variable {k d p : ℕ}

theorem normalized_regular_ge [Fact p.Prime] (hp : p ≠ 2)
    (hd : 4*k+8 ≤ d) (Δ : Fin (k+1) → Point d) (n : ℕ) :
    1 - 1/(p:ℝ)^2 ≤ (p:ℝ)^((k:ℝ)*((k:ℝ)+1-2*d)/2) * (regularGramCount Δ p n : ℝ) := by
  have hp0 := (Fact.out : p.Prime).pos
  have hp' : 0 < (p:ℝ) := by positivity
  have hle : 1 ≤ p^2 := Nat.one_le_pow _ _ hp0
  have h : (p:ℝ)^(d*k) * ((p:ℝ)^2-1) ≤
      (regularGramCount Δ p n:ℝ) * (p:ℝ)^((k+1).choose 2) * (p:ℝ)^2 := by
    have ha := Nat.cast_le (α := ℝ) |>.mpr (GramChart.regular_mass hp hd Δ n)
    push_cast [Nat.cast_sub hle] at ha
    exact ha
  have he : (k:ℝ)*((k:ℝ)+1-2*d)/2 = (((k+1).choose 2 : ℕ):ℝ) - ↑(d*k) := by
    have hc := Nat.add_one_mul_choose_eq k 1
    simp only [Nat.choose_one_right] at hc
    have ht : (2:ℝ) * ((k+1).choose 2:ℝ) = ((k:ℝ)+1)*k := by
      exact_mod_cast (show 2*((k+1).choose 2) = (k+1)*k by linarith)
    push_cast
    linarith
  rw [he,Real.rpow_sub hp',Real.rpow_natCast,Real.rpow_natCast]
  field_simp
  linarith

private def factor (n : ℕ) := 1 - 1/(n:ℝ)^2

private theorem factor_nonneg (n : ℕ) (hn : 2 ≤ n) : 0 ≤ factor n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < (n:ℝ)^2)).mpr (by nlinarith))

private theorem factor_prod (m : ℕ) :
    ∏ n ∈ Icc 2 (m+1), factor n = ((m:ℝ)+2)/(2*((m:ℝ)+1)) := by
  induction m with
  | zero => norm_num [Icc_eq_empty_of_lt (by decide : (1:ℕ) < 2)]
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega : 2 ≤ m+1+1), ih, factor]
    push_cast
    field_simp
    <;> ring

theorem odd_factor_prod (S : Finset Nat.Primes) :
    (1:ℝ)/2 ≤ ∏ p ∈ S, (1 - 1/(p.val:ℝ)^2) := by
  let T := S.image Subtype.val
  let m := T.sup id
  have hsub : T ⊆ Icc 2 (m+1) := by
    intro i hi
    have hu : i ≤ m := le_sup (f := id) hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨p.property.two_le,by omega⟩
  calc
    (1:ℝ)/2 ≤ ∏ n ∈ Icc 2 (m+1), factor n := by
      rw [factor_prod]
      field_simp
      <;> linarith
    _ ≤ ∏ n ∈ T, factor n := prod_le_prod_of_subset_of_le_one hsub
      (fun i hi => factor_nonneg i (mem_Icc.mp hi).1)
      (fun i _ _ => sub_le_self _ (by positivity))
    _ = _ := prod_image Nat.Primes.coe_nat_injective.injOn

/-- Uniform in the multiplier and integral Gram target. The constant depends only on k and d. -/
theorem gram_euler_lower_general {Δ : Fin (k+1) → Point d} (ρ : GramLocalDensities Δ)
    (hd : 4*k+8 ≤ d)
    (n : ℕ) (hn : 0 < n) :
    (1:ℝ)/2 * (2:ℝ)^((k:ℝ)*((k:ℝ)+1-2*d)) ≤ ρ.product n := by
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  have htwo := two_local_density_ge_general Δ ρ n hn hd
  apply ge_of_tendsto (ρ.primeProduct n hn)
  filter_upwards [eventually_ge_atTop ({two} : Finset Nat.Primes)] with S hs
  have ht : two ∈ S := hs (mem_singleton_self two)
  have hos : (1:ℝ)/2 ≤ ∏ p ∈ S.erase two, ρ.atPrime n p := by
    apply (odd_factor_prod (S.erase two)).trans
    apply prod_le_prod (fun p _ => factor_nonneg p.val p.property.two_le)
    intro p hp
    have hp2 : p.val ≠ 2 := fun h => (mem_erase.mp hp).1 (Subtype.ext h)
    have : Fact p.val.Prime := ⟨p.property⟩
    exact (normalized_regular_ge hp2 hd Δ n).trans (odd_local_density_ge Δ ρ n hn p hp2)
  rw [← prod_erase_mul S (ρ.atPrime n) ht]
  exact mul_le_mul hos htwo (by positivity) (by linarith)

theorem gram_euler_lower {Δ : Fin (k+1) → Point d} (ρ : GramLocalDensities Δ)
    (hd : 4*k+8 ≤ d) (_hG : ∀ i j, (16:ℤ) ∣ referenceGram Δ i j)
    (n : ℕ) (hn : 0 < n) :
    (1:ℝ)/2 * (2:ℝ)^((k:ℝ)*((k:ℝ)+1-2*d)) ≤ ρ.product n :=
  gram_euler_lower_general ρ hd n hn

/-- The classical lower bound follows from the theta estimate once the local
limits have been identified. No lower bound for their product is assumed. -/
theorem kitaoka_of_theta_general {Δ : Fin (k+1) → Point d}
    (hk : 0 < k) (hd : 4*k+8 ≤ d) (hΔ : Nondegenerate Δ)
    (ρ : GramLocalDensities Δ) (hC : GramThetaError ρ) : KitaokaLowerBound Δ := by
  apply kitaokaLowerBound_of_classical_estimates hk (by omega) hΔ ρ _ hC
  refine ⟨1/2 * (2:ℝ)^((k:ℝ)*((k:ℝ)+1-2*d)),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact gram_euler_lower_general ρ hd n hn

theorem kitaoka_of_theta {Δ : Fin (k+1) → Point d}
    (hk : 0 < k) (hd : 4*k+8 ≤ d) (hΔ : StandardShape Δ)
    (ρ : GramLocalDensities Δ) (hC : GramThetaError ρ) : KitaokaLowerBound Δ :=
  kitaoka_of_theta_general hk hd hΔ.1 ρ hC

end
end LottTheorems.Simplex
