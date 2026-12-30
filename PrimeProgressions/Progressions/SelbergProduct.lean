import Progressions.SelbergVector
import Progressions.BadPrimeProduct

/-!
# Scalar sieve estimate and multiplication over the coordinates

The main divisor-density sum includes the factor (φ(W) log R/W)^k.
The same constant can be used outside and inside the exponential by
enlarging it. It is fixed before choosing the required accuracy.
-/
open Finset Real Filter
open scoped Topology
noncomputable section
namespace Progressions.Selberg

def MainEstimate (w : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∀ K : ℕ, ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u < u₀ →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ {α : Type} [Fintype α], Fintype.card α ≤ K →
    ∀ b : ℕ, Nat.Coprime (Progressions.modulus w X) b →
    ∀ h : α → ℤ, (∀ i, |h i| ≤ ((size w X).sqrt:ℤ)) →
      let R := (size w X:ℝ)^u
      |main χ (Progressions.modulus w X) b R h - 1| ≤
        ε + A * (exp (A * badMass (level w X) (R ^ log R) h) - 1)

variable {α : Type} {d k K : ℕ} {A ε B C u w : ℝ} {χ : ℝ → ℝ}

theorem prod_error (s : Finset α) (f : α → ℝ) :
    |(∏ i ∈ s, f i) - 1| + 1 ≤ ∏ i ∈ s, (|f i - 1| + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    have he := norm_mul_error ((f i:ℝ):ℂ) ((∏ j ∈ s, f j : ℝ):ℂ)
    rw [← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      ← Complex.ofReal_sub,← Complex.ofReal_sub] at he
    simp only [Complex.norm_real,Real.norm_eq_abs] at he
    exact he.trans (mul_le_mul_of_nonneg_left ih (by positivity))

theorem amplify (ha : 0 ≤ A) (hB : 0 ≤ B) :
    A * (exp (A*B) - 1) + 1 ≤ exp ((⌈A⌉₊:ℝ) * (A*B)) := by
  have he : 0 ≤ exp (A*B) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  rw [Real.exp_nat_mul]
  refine (add_le_add_left (mul_le_mul_of_nonneg_right (Nat.le_ceil A) he) 1).trans ?_
  have hh := one_add_mul_le_pow (show -2 ≤ exp (A*B) - 1 by linarith) ⌈A⌉₊
  rw [add_sub_cancel,add_comm] at hh
  exact hh

theorem product_bound {f : Fin d → ℝ} {b : Fin d → ℝ}
    (ha : 0 ≤ A) (he : 0 < ε) (hB : 0 ≤ B) (hb : ∀ i, b i ≤ B)
    (hk : (d:ℝ) * (⌈A⌉₊ * A) ≤ k)
    (hf : ∀ i, |f i - 1| ≤ 2*ε + A*(exp (A*b i) - 1)) :
    |(∏ i, f i) - 1| ≤ ((1+2*ε)^d - 1) + (1+2*ε)^d * (exp ((k:ℝ)*B) - 1) := by
  let E := exp ((⌈A⌉₊:ℝ) * (A*B))
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hs (i : Fin d) : |f i - 1| + 1 ≤ (1+2*ε)*E := by
    have hi : A*(exp (A*b i) - 1) + 1 ≤ E :=
      (add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb i) ha)) _) ha) _).trans
        (amplify ha hB)
    nlinarith [hf i]
  have hp : E^d ≤ exp ((k:ℝ)*B) := by
    rw [show E = exp ((⌈A⌉₊:ℝ) * (A*B)) from rfl,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [← mul_assoc,← mul_assoc, mul_assoc (d:ℝ) _ A]
    exact mul_le_mul_of_nonneg_right hk hB
  have h := (prod_error univ f).trans (prod_le_prod (fun _ _ => by positivity)
    (fun i _ => hs i))
  rw [prod_const,card_univ,Fintype.card_fin,mul_pow] at h
  linarith [h.trans (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (1+2*ε)^d))]

theorem tolerance (d : ℕ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ((1+2*δ)^d - 1) + (1+2*δ)^d * δ ≤ ε := by
  have ht : Continuous (fun δ : ℝ => ((1+2*δ)^d - 1) + (1+2*δ)^d * δ) := by fun_prop
  have h : Tendsto (fun δ : ℝ => ((1+2*δ)^d - 1) + (1+2*δ)^d * δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.continuousAt (x:=0)).continuousWithinAt (s:=Set.Ioi 0)
      |>.tendsto
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hd,hδ⟩ := (hpos.and (h.eventually (gt_mem_nhds he))).exists
  exact ⟨δ,hd,hδ.le⟩


theorem MainEstimate.cyclic_bound (h : MainEstimate w χ)
    (hw : 0 < w) (hw' : w ≤ 1) (hχ : Cutoff χ) (hc : ∀ x, |χ x| ≤ C) (K : ℕ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u < u₀ →
    u ≤ 1 ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero (size w X)],
    ∀ {α : Type} [Fintype α], Fintype.card α ≤ K →
    ∀ b : ℕ, Nat.Coprime (Progressions.modulus w X) b →
    ∀ h : α → ℤ, (∀ i, |h i| ≤ ((size w X).sqrt:ℤ)) →
      let R := (size w X:ℝ)^u
      |cyclic (size w X) χ (Progressions.modulus w X) b R h - 1| ≤
        2*ε + A * (exp (A * badMass (level w X) (R ^ log R) h) - 1) := by
  obtain ⟨r,hr,hr'⟩ := h K
  refine ⟨min r (min 1 (1 / ((10*K+2:ℕ):ℝ))), by positivity,?_⟩
  intro u hu hu'
  obtain ⟨hur,hu₁,hk⟩ := (lt_min_iff.mp hu').imp_right lt_min_iff.mp
  have hku := ((lt_div_iff₀ (by positivity : (0:ℝ) < ((10*K+2:ℕ):ℝ))).mp hk).le
  obtain ⟨a,ha,hf⟩ := hr' u hu hur
  refine ⟨hu₁.le,a,ha,?_⟩
  intro ε he
  have hc' : ∀ x, |χ x| ≤ max 1 C := fun x => (hc x).trans (le_max_right _ _)
  have hbig : ∀ᶠ X : ℕ in atTop, 1 < Progressions.modulus w X := by
    filter_upwards [(BadPrime.level_large hw).eventually (eventually_gt_atTop 1)] with X hX
    exact Nat.le_of_dvd (primorial_pos _) (Nat.prime_two.dvd_primorial_iff.mpr hX)
  filter_upwards [hf ε he,hbig,(size_large hw hw').eventually
    (eventually_cyclic_error hχ hc' (le_max_left _ _) hu hku he)] with X hmain hW hcy
  intro inst β _ hβ b hb h hh
  dsimp only
  apply (abs_sub_le _ (main χ (Progressions.modulus w X) b ((size w X:ℝ)^u) h) _).trans
  rw [two_mul,add_assoc]
  exact add_le_add (hcy hβ _ _ hW hb h hh) (hmain hβ b hb h hh)

end Progressions.Selberg
