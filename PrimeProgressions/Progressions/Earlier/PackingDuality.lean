import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# A finite capacitated packing duality implication

The proof uses mathlib's geometric Hahn--Banach separation theorem for a compact
convex set and a closed convex set. No LP duality statement is assumed.
-/

open scoped BigOperators
open Finset Set

namespace PrimeLattice.Packing

variable {Ω E : Type*} [Fintype Ω] [Fintype E]

noncomputable def loadMap (h : E → Ω → ℝ) : (E → ℝ) →ₗ[ℝ] (Option Ω → ℝ) where
  toFun x k := match k with
    | none => - ∑ e, x e
    | some c => ∑ e, x e * h e c
  map_add' x y := by
    ext k
    cases k <;> simp [Finset.sum_add_distrib, add_mul, add_comm]
  map_smul' r x := by
    ext k
    cases k <;> simp [Finset.mul_sum, mul_assoc]

noncomputable def targetVector (π : Ω → ℝ) (t : ℝ) : Option Ω → ℝ
  | none => -t
  | some c => π c

theorem linear_functional_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) :
    f v = ∑ k, v k * f (Pi.single k 1) := by
  have hv : v = ∑ k, v k • Pi.single k (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  calc
    f v = f (∑ k, v k • Pi.single k (1 : ℝ)) := congrArg f hv
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

/-- The finite capped packing existence implication. The only dual hypothesis is
the explicit inequality for every nonnegative price vector. -/
theorem exists_packing_of_dual_bound
    (π : Ω → ℝ) (h : E → Ω → ℝ) (cap : E → ℝ) (t : ℝ)
    (hπ : ∀ c, 0 ≤ π c) (hcap : ∀ e, 0 ≤ cap e)
    (hdual : ∀ F : Ω → ℝ, (∀ c, 0 ≤ F c) →
      t ≤ (∑ c, π c * F c) +
        ∑ e, cap e * max (1 - ∑ c, h e c * F c) 0) :
    ∃ x : E → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ cap e) ∧
      (∀ c, ∑ e, x e * h e c ≤ π c) ∧ t ≤ ∑ e, x e := by
  classical
  let A := loadMap h
  let b := targetVector π t
  let K : Set (Option Ω → ℝ) := A '' Set.Icc 0 cap
  have hKconv : Convex ℝ K := (convex_Icc (0 : E → ℝ) cap).linear_image A
  have hKcompact : IsCompact K :=
    isCompact_Icc.image A.continuous_of_finiteDimensional
  have htargetconv : Convex ℝ (Set.Iic b) := convex_Iic b
  have htargetclosed : IsClosed (Set.Iic b) := isClosed_Iic
  by_contra hn
  have hdisj : Disjoint K (Set.Iic b) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxb
    apply hn
    refine ⟨x, fun e => ⟨hx.1 e, hx.2 e⟩, ?_, ?_⟩
    · intro c
      exact hxb (some c)
    · have hh := hxb none
      simpa [A, b, loadMap, targetVector] using hh
  obtain ⟨f, u, v, hfu, huv, hvf⟩ :=
    geometric_hahn_banach_compact_closed hKconv hKcompact
      htargetconv htargetclosed hdisj
  have hzeroK : (0 : Option Ω → ℝ) ∈ K := by
    refine ⟨0, ⟨le_rfl, hcap⟩, ?_⟩
    exact A.map_zero
  have hfb : 0 < f b := by
    have h0 := hfu 0 hzeroK
    have hb := hvf b (Set.mem_Iic.mpr le_rfl)
    simp only [map_zero] at h0
    linarith
  have hfneg (k : Option Ω) : f (Pi.single k 1) ≤ 0 := by
    by_contra! hk
    let r : ℝ := (f b - v + 1) / f (Pi.single k 1)
    have hr : 0 ≤ r := by
      have hb := hvf b (Set.mem_Iic.mpr le_rfl)
      exact le_of_lt (div_pos (by linarith) hk)
    have hmem : b - r • Pi.single k (1 : ℝ) ∈ Set.Iic b := by
      intro j
      dsimp
      have hsingle : 0 ≤ (Pi.single k (1 : ℝ) : Option Ω → ℝ) j := by
        simp only [Pi.single_apply]
        split_ifs <;> norm_num
      exact sub_le_self _ (mul_nonneg hr hsingle)
    have hh := hvf _ hmem
    rw [map_sub, map_smul] at hh
    simp only [smul_eq_mul] at hh
    have heq : r * f (Pi.single k 1) = f b - v + 1 := by
      dsimp [r]
      exact div_mul_cancel₀ _ (ne_of_gt hk)
    rw [heq] at hh
    linarith
  let q : ℝ := - f (Pi.single none 1)
  have hq : 0 < q := by
    have hqnonneg : 0 ≤ q := neg_nonneg.mpr (hfneg none)
    by_contra! hqnot
    have hqzero : q = 0 := le_antisymm hqnot hqnonneg
    have hnone : f (Pi.single none 1) = 0 := by
      dsimp [q] at hqzero
      linarith
    have hrep := linear_functional_eq_sum f b
    simp only [Fintype.sum_option, targetVector, b, hnone, mul_zero, zero_add] at hrep
    have hs : (∑ c, π c * f (Pi.single (some c) 1)) ≤ 0 :=
      Finset.sum_nonpos fun c _ => mul_nonpos_of_nonneg_of_nonpos (hπ c) (hfneg (some c))
    linarith
  let F : Ω → ℝ := fun c => - f (Pi.single (some c) 1) / q
  have hF : ∀ c, 0 ≤ F c := fun c =>
    div_nonneg (neg_nonneg.mpr (hfneg (some c))) hq.le
  have hfcolor (c : Ω) : f (Pi.single (some c) 1) = -q * F c := by
    dsimp [F]
    have hcancel := div_mul_cancel₀ (-f (Pi.single (some c) 1)) (ne_of_gt hq)
    nlinarith
  have hfnone : f (Pi.single none 1) = -q := by simp [q]
  let x : E → ℝ := fun e =>
    if 0 ≤ 1 - ∑ c, h e c * F c then cap e else 0
  have hx : x ∈ Set.Icc (0 : E → ℝ) cap := by
    constructor <;> intro e <;> dsimp [x]
    · split_ifs <;> simp [hcap]
    · split_ifs <;> simp [hcap]
  have hfx : f (A x) < f b := by
    have ha := hfu (A x) ⟨x, hx, rfl⟩
    have hb := hvf b (Set.mem_Iic.mpr le_rfl)
    linarith
  have hreprA : f (A x) =
      q * (∑ e, x e * (1 - ∑ c, h e c * F c)) := by
    let fA : (E → ℝ) →L[ℝ] ℝ := f.comp
      { toLinearMap := A, cont := A.continuous_of_finiteDimensional }
    have he (e : E) : fA (Pi.single e 1) =
        q * (1 - ∑ c, h e c * F c) := by
      have hAnone : A (Pi.single e 1) none = -1 := by simp [A, loadMap]
      have hAsome (c : Ω) : A (Pi.single e 1) (some c) = h e c := by
        simp [A, loadMap, Pi.single_apply, ite_mul]
      change f (A (Pi.single e 1)) = _
      rw [linear_functional_eq_sum]
      simp only [Fintype.sum_option, hAnone, hAsome, hfnone, hfcolor]
      have hs : (∑ c, h e c * (-q * F c)) = -q * ∑ c, h e c * F c := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c hc
        ring
      rw [hs]
      ring
    change fA x = _
    rw [linear_functional_eq_sum]
    simp only [he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he'
    ring
  have hreprb : f b = q * (t - ∑ c, π c * F c) := by
    rw [linear_functional_eq_sum]
    simp only [Fintype.sum_option, b, targetVector, hfnone, hfcolor]
    simp only [Finset.mul_sum, mul_sub, mul_neg, neg_mul,
      Finset.sum_neg_distrib]
    ring
  have hmax : (∑ e, x e * (1 - ∑ c, h e c * F c)) =
      ∑ e, cap e * max (1 - ∑ c, h e c * F c) 0 := by
    apply Finset.sum_congr rfl
    intro e he
    dsimp [x]
    split_ifs with he
    · rw [max_eq_left he]
    · rw [max_eq_right (le_of_not_ge he)]
      ring
  rw [hreprA, hreprb, hmax] at hfx
  have hd := hdual F hF
  nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hd)]

end PrimeLattice.Packing
