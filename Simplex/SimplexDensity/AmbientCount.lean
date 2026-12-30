import SimplexDensity.Counting
import SimplexDensity.LatticeGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card

/-!
# From anchored Gram representations to the ambient simplex count

The representation estimate is kept as a precisely stated external input.
All translations into the interior of the finite box are explicit injections.
-/

noncomputable section
open scoped BigOperators

namespace SimplexDensity
open SimplexDensity.LatticeGeometry

def anchoredGram {k d : ℕ} (v : Configuration (k + 1) d) : Matrix (Fin k) (Fin k) ℤ :=
  fun i j => integerDot (v i.succ - v 0) (v j.succ - v 0)

def GramRepresentations {k d : ℕ} (v : Configuration (k + 1) d) (n : ℤ) :=
  {m : Fin k → Point d // ∀ i j, integerDot (m i) (m j) = n * anchoredGram v i j}

theorem anchoredGram_posDef {k d : ℕ} {v : Configuration (k + 1) d}
    (hv : nondegenerate v) : Matrix.PosDef ((anchoredGram v).map (Int.cast : ℤ → ℝ)) := by
  let p : Fin (k + 1) → Fin d → ℝ := fun i j => (v i j : ℝ)
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ p 0).mp hv
  let a : Fin k → {i : Fin (k + 1) // i ≠ 0} := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
  have ha : Function.Injective a := by
    intro i j h
    exact Fin.succ_injective k (congrArg Subtype.val h)
  have hlin := hli.comp a ha
  have hlinE := hlin.map' (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
    (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective)
  have hlinExplicit : LinearIndependent ℝ (fun i : Fin k =>
      integerEmbedding d (v i.succ - v 0)) := by
    convert! hlinE using 1
    ext i j
    simp [integerEmbedding, p, a]
  have heq : (anchoredGram v).map (Int.cast : ℤ → ℝ) =
      Matrix.gram ℝ (fun i : Fin k => integerEmbedding d (v i.succ - v 0)) := by
    ext i j
    simp [anchoredGram, Matrix.gram_apply, integerDot, integerEmbedding,
      EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm]
  rw [heq]
  exact Matrix.posDef_gram_of_linearIndependent hlinExplicit

def anchoredConfiguration {k d : ℕ} (x : Point d) (m : Fin k → Point d) :
    Configuration (k + 1) d := Fin.cons x (fun i => x + m i)

@[simp] theorem anchoredConfiguration_zero {k d : ℕ} (x : Point d) (m : Fin k → Point d) :
    anchoredConfiguration x m 0 = x := rfl

@[simp] theorem anchoredConfiguration_succ {k d : ℕ} (x : Point d) (m : Fin k → Point d)
    (i : Fin k) : anchoredConfiguration x m i.succ = x + m i := rfl

theorem anchoredConfiguration_integerShape {k d : ℕ} {v : Configuration (k + 1) d}
    {n : ℤ} (x : Point d) (m : GramRepresentations v n) :
    IntegerShape v (anchoredConfiguration x m.val) n := by
  apply (integerShape_iff_gram v _ n 0).mpr
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [integerDot]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [integerDot]
    · simpa [anchoredGram] using m.property i j

theorem anchoredConfiguration_injective {k d : ℕ} :
    Function.Injective (fun p : Point d × (Fin k → Point d) => anchoredConfiguration p.1 p.2) := by
  intro p q h
  have hx : p.1 = q.1 := congrFun h 0
  apply Prod.ext hx
  funext i
  have hi := congrFun h i.succ
  simpa [hx] using hi

theorem gramRepresentation_coordinate_sq {k d : ℕ} {v : Configuration (k + 1) d}
    {n : ℤ} (m : GramRepresentations v n) (i : Fin k) (j : Fin d) :
    (m.val i j) ^ 2 ≤ n * squaredDistance (v i.succ) (v 0) := by
  have h := m.property i i
  rw [anchoredGram, integerDot_sub_self] at h
  rw [← h]
  unfold integerDot
  simp only [← pow_two]
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- An integral radius constant is enough; a sharp Euclidean diameter is
unnecessary for the interior-box injection. -/
def AnchorRadiusBound {k d : ℕ} (v : Configuration (k + 1) d) (D : ℕ) : Prop :=
  ∀ i : Fin k, 2 * squaredDistance (v i.succ) (v 0) ≤ (D : ℤ) ^ 2

theorem gramRepresentation_coordinate_bound {k d R D : ℕ} {v : Configuration (k + 1) d}
    (hD : AnchorRadiusBound v D) {n : ℤ} (hn : n ∈ scaleWindow R)
    (m : GramRepresentations v n) (i : Fin k) (j : Fin d) : |m.val i j| ≤ (D * R : ℕ) := by
  have hsq := gramRepresentation_coordinate_sq m i j
  have hdist := squaredDistance_nonneg (v i.succ) (v 0)
  have hn' := (Finset.mem_Ico.mp hn).2.le
  have hscale := mul_le_mul_of_nonneg_right hn' hdist
  have hDscale := mul_le_mul_of_nonneg_left (hD i) (sq_nonneg (R : ℤ))
  have hbound : (m.val i j) ^ 2 ≤ ((D * R : ℕ) : ℤ) ^ 2 := by
    push_cast
    nlinarith
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa using hbound)

theorem exists_anchorRadiusBound {k d : ℕ} (v : Configuration (k + 1) d) :
    ∃ D : ℕ, 0 < D ∧ AnchorRadiusBound v D := by
  let S : ℕ := ∑ i : Fin k, (squaredDistance (v i.succ) (v 0)).toNat
  refine ⟨2 * S + 1, by omega, ?_⟩
  intro i
  have hi : (squaredDistance (v i.succ) (v 0)).toNat ≤ S :=
    Finset.single_le_sum (f := fun i : Fin k => (squaredDistance (v i.succ) (v 0)).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hi' : squaredDistance (v i.succ) (v 0) ≤ (S : ℤ) := by
    have hcast : ((squaredDistance (v i.succ) (v 0)).toNat : ℤ) ≤ S := by exact_mod_cast hi
    simpa only [Int.toNat_of_nonneg (squaredDistance_nonneg _ _)] using hcast
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℤ) S]

theorem gramRepresentations_finite_in_window {k d R D : ℕ} {v : Configuration (k + 1) d}
    (hD : AnchorRadiusBound v D) {n : ℤ} (hn : n ∈ scaleWindow R) :
    Finite (GramRepresentations v n) := by
  classical
  let B : Finset (Fin k → Point d) := Fintype.piFinset fun _ =>
    Fintype.piFinset fun _ => Finset.Icc (-((D * R : ℕ) : ℤ)) ((D * R : ℕ) : ℤ)
  let f : GramRepresentations v n → {m // m ∈ B} := fun m => ⟨m.val, by
    simp only [B, Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun i j => abs_le.mp (gramRepresentation_coordinate_bound hD hn m i j)⟩
  exact Finite.of_injective f (fun m l h => Subtype.ext (congrArg
    (fun a : {m // m ∈ B} => a.val) h))

def interiorBox (d N S : ℕ) : Finset (Point d) :=
  Fintype.piFinset (fun _ => Finset.Icc (1 + (S : ℤ)) ((N : ℤ) - S))

@[simp] theorem mem_interiorBox {d N S : ℕ} {x : Point d} :
    x ∈ interiorBox d N S ↔ ∀ j, 1 + (S : ℤ) ≤ x j ∧ x j ≤ (N : ℤ) - S := by
  simp [interiorBox, Fintype.mem_piFinset]

theorem interiorBox_card (d N S : ℕ) : (interiorBox d N S).card = (N - 2 * S) ^ d := by
  simp only [interiorBox, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have h : (N : ℤ) - S + 1 - (1 + S) = (N : ℤ) - (2 * S : ℕ) := by push_cast; ring
  rw [h]
  congr 1
  omega

theorem anchoredConfiguration_mem_box {k d N R D : ℕ} {v : Configuration (k + 1) d}
    (hD : AnchorRadiusBound v D) {n : ℤ} (hn : n ∈ scaleWindow R)
    {x : Point d} (hx : x ∈ interiorBox d N (D * R)) (m : GramRepresentations v n) :
    ∀ i, anchoredConfiguration x m.val i ∈ integerBox d N := by
  intro i
  apply mem_integerBox.mpr
  intro j
  have hxj := mem_interiorBox.mp hx j
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [anchoredConfiguration_zero]
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (D * R)]
  · have hm := abs_le.mp (gramRepresentation_coordinate_bound hD hn m i j)
    simp only [anchoredConfiguration_succ, Pi.add_apply]
    constructor <;> linarith

def interiorRepresentationInjection {k d N R D : ℕ} {v : Configuration (k + 1) d}
    (hD : AnchorRadiusBound v D) {n : ℤ} (hn : n ∈ scaleWindow R) :
    {x // x ∈ interiorBox d N (D * R)} × GramRepresentations v n →
      {z // z ∈ shapeSolutions v (integerBox d N) n} := fun p =>
  ⟨anchoredConfiguration p.1.val p.2.val, mem_shapeSolutions.mpr
    ⟨anchoredConfiguration_mem_box hD hn p.1.property p.2,
      anchoredConfiguration_integerShape p.1.val p.2⟩⟩

theorem interiorRepresentationInjection_injective {k d N R D : ℕ}
    {v : Configuration (k + 1) d} (hD : AnchorRadiusBound v D)
    {n : ℤ} (hn : n ∈ scaleWindow R) :
    Function.Injective (interiorRepresentationInjection (N := N) hD hn) := by
  intro p q h
  have hpq := @anchoredConfiguration_injective k d (p.1.val, p.2.val) (q.1.val, q.2.val)
    (congrArg (fun z : {z // z ∈ shapeSolutions v (integerBox d N) n} => z.val) h)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hpq)) (Subtype.ext (congrArg Prod.snd hpq))

theorem shapeSolutions_card_lower {k d N R D : ℕ} {v : Configuration (k + 1) d}
    (hD : AnchorRadiusBound v D) {n : ℤ} (hn : n ∈ scaleWindow R) :
    (interiorBox d N (D * R)).card * Nat.card (GramRepresentations v n) ≤
      (shapeSolutions v (integerBox d N) n).card := by
  have h := Nat.card_le_card_of_injective (interiorRepresentationInjection (N := N) hD hn)
    (interiorRepresentationInjection_injective hD hn)
  simpa only [Nat.card_prod, Nat.card_eq_finsetCard] using h

theorem interiorBox_card_lower {d N S : ℕ} (hS : 4 * S ≤ N) :
    (N : ℝ) ^ d / (2 : ℝ) ^ d ≤ (interiorBox d N S).card := by
  rw [interiorBox_card, Nat.cast_pow, ← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hNS : 2 * S ≤ N := by omega
  rw [Nat.cast_sub hNS]
  have hSr : 4 * (S : ℝ) ≤ N := by exact_mod_cast hS
  push_cast
  linarith

/-- The only representation-theoretic input used by the ambient count.
The exponent is `(K-1)(d-K)/2`, with `K=k+1`. -/
def KitaokaRepresentationEstimate {k d : ℕ} (v : Configuration (k + 1) d) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℤ, (n₀ : ℤ) ≤ n → 0 < n →
    c * (n : ℝ) ^ ((k * (d - (k + 1)) : ℕ) / (2 : ℝ)) ≤ Nat.card (GramRepresentations v n)

theorem scaleWindow_rpow_lower {R : ℕ} {n : ℤ} (hn : n ∈ scaleWindow R) (e : ℕ) :
    (R : ℝ) ^ e ≤ (n : ℝ) ^ ((e : ℝ) / 2) := by
  have hRn : (R : ℝ) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast (Finset.mem_Ico.mp hn).1
  have hpow : ((R : ℝ) ^ 2) ^ ((e : ℝ) / 2) = (R : ℝ) ^ e := by
    rw [← Real.rpow_natCast (R : ℝ) 2, ← Real.rpow_mul (by positivity)]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * ((e : ℝ) / 2) = e by ring, Real.rpow_natCast]
  rw [← hpow]
  exact Real.rpow_le_rpow (sq_nonneg _) hRn (by positivity)

theorem shapeSolutions_count_normalization {k d N R D : ℕ} {v : Configuration (k + 1) d}
    (hD : AnchorRadiusBound v D) (hmargin : 4 * (D * R) ≤ N)
    {n : ℤ} (hn : n ∈ scaleWindow R) {c : ℝ} (hc : 0 ≤ c)
    (hrep : c * (n : ℝ) ^ ((k * (d - (k + 1)) : ℕ) / (2 : ℝ)) ≤
      Nat.card (GramRepresentations v n)) :
    (c / (2 : ℝ) ^ d) * (N : ℝ) ^ d * (R : ℝ) ^ (k * (d - (k + 1))) ≤
      (shapeSolutions v (integerBox d N) n).card := by
  have hp := (mul_le_mul_of_nonneg_left (scaleWindow_rpow_lower hn (k * (d - (k + 1)))) hc).trans hrep
  have hcard : ((interiorBox d N (D * R)).card : ℝ) * Nat.card (GramRepresentations v n) ≤
      (shapeSolutions v (integerBox d N) n).card := by
    exact_mod_cast shapeSolutions_card_lower (N := N) hD hn
  have hprod := mul_le_mul (interiorBox_card_lower (d := d) hmargin) hp
    (by positivity) (by positivity : 0 ≤ ((interiorBox d N (D * R)).card : ℝ))
  apply le_trans _ (hprod.trans hcard)
  apply le_of_eq
  ring

theorem configurationCount_lower_of_each_scale {K d R N : ℕ}
    (v : Configuration K d) (hR : 0 < R) {C : ℝ}
    (hscale : ∀ n ∈ scaleWindow R, C ≤ (shapeSolutions v (integerBox d N) n).card) :
    C ≤ configurationCount v R (integerBox d N) := by
  calc
    C = (∑ n ∈ scaleWindow R, scaleWeight R n) * C := by rw [sum_scaleWeight hR, one_mul]
    _ = ∑ n ∈ scaleWindow R, scaleWeight R n * C := Finset.sum_mul _ _ _
    _ ≤ configurationCount v R (integerBox d N) := by
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_left (hscale n hn) (scaleWeight_nonneg R n)

/-- An explicit ambient normalization, with constants and threshold supplied
only by the cited representation estimate. -/
theorem ambient_count_of_representation_estimate {k d : ℕ} {v : Configuration (k + 1) d}
    (hrep : KitaokaRepresentationEstimate v) :
    ∃ c : ℝ, 0 < c ∧ ∃ D n₀ : ℕ, 0 < D ∧ AnchorRadiusBound v D ∧
      ∀ N R : ℕ, 0 < R → n₀ ≤ R ^ 2 → 4 * (D * R) ≤ N →
        c * (N : ℝ) ^ d * (R : ℝ) ^ (k * (d - (k + 1))) ≤
          configurationCount v R (integerBox d N) := by
  obtain ⟨c, hc, n₀, hrep⟩ := hrep
  obtain ⟨D, hDpos, hD⟩ := exists_anchorRadiusBound v
  refine ⟨c / (2 : ℝ) ^ d, by positivity, D, n₀, hDpos, hD, ?_⟩
  intro N R hR hR₀ hmargin
  apply configurationCount_lower_of_each_scale v hR
  intro n hn
  apply shapeSolutions_count_normalization hD hmargin hn hc.le
  apply hrep n _ (scaleWindow_pos hR hn)
  have hnR := (Finset.mem_Ico.mp hn).1
  have hcast : (n₀ : ℤ) ≤ (R : ℤ) ^ 2 := by exact_mod_cast hR₀
  exact hcast.trans hnR

theorem ambient_exponent_eq (k d : ℕ) :
    k * (d - (k + 1)) = k * d - 2 * ((k + 1).choose 2) := by
  have hc := Nat.add_one_mul_choose_eq k 1
  simp only [Nat.choose_one_right] at hc
  have hc' : 2 * ((k + 1).choose 2) = k * (k + 1) := by nlinarith [hc]
  rw [Nat.mul_sub_left_distrib, hc']

theorem floor_scale_margin {N D : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hDσ : 4 * (D : ℝ) * σ ≤ 1) : 4 * (D * ⌊σ * N⌋₊) ≤ N := by
  have hf := Nat.floor_le (show 0 ≤ σ * N by positivity)
  have hm := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 4 * (D : ℝ))
  have hbound := mul_le_mul_of_nonneg_right hDσ (Nat.cast_nonneg (α := ℝ) N)
  have h : 4 * ((D : ℝ) * (⌊σ * N⌋₊ : ℝ)) ≤ N := by nlinarith
  exact_mod_cast h

theorem floor_scale_above_threshold {N n₀ : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (hN : ⌈((n₀ : ℝ) + 2) / σ⌉₊ ≤ N) :
    0 < ⌊σ * N⌋₊ ∧ n₀ ≤ ⌊σ * N⌋₊ ^ 2 := by
  have hNr : ((n₀ : ℝ) + 2) / σ ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hscale := (div_le_iff₀ hσ).mp hNr
  have hfloor : n₀ + 1 ≤ ⌊σ * N⌋₊ := by
    apply Nat.le_floor
    push_cast
    nlinarith
  constructor
  · omega
  · nlinarith

/-- The manuscript normalization at `R = floor (σ N)`, for every sufficiently
large box, with all constants independent of `N`. -/
theorem ambient_count_floor_scale_bounded {k d : ℕ} {v : Configuration (k + 1) d}
    (hrep : KitaokaRepresentationEstimate v) :
    ∃ c σ : ℝ, 0 < c ∧ 0 < σ ∧ σ ≤ 1 ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ^ d * (⌊σ * N⌋₊ : ℝ) ^ (k * d - 2 * ((k + 1).choose 2)) ≤
        configurationCount v ⌊σ * N⌋₊ (integerBox d N) := by
  obtain ⟨c, hc, D, n₀, hDpos, hD, hcount⟩ := ambient_count_of_representation_estimate hrep
  let σ : ℝ := 1 / (8 * (D : ℝ))
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ1 : σ ≤ 1 := by
    dsimp [σ]
    have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hDpos
    apply (div_le_one (by positivity)).mpr
    linarith
  have hDσ : 4 * (D : ℝ) * σ ≤ 1 := by
    dsimp [σ]
    have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
    rw [mul_one_div]
    apply (div_le_one (by positivity : 0 < 8 * (D : ℝ))).mpr
    linarith
  refine ⟨c, σ, hc, hσ, hσ1, ⌈((n₀ : ℝ) + 2) / σ⌉₊, ?_⟩
  intro N hN
  have hscale := floor_scale_above_threshold hσ hN
  have h := hcount N ⌊σ * N⌋₊ hscale.1 hscale.2 (floor_scale_margin hσ.le hDσ)
  rwa [ambient_exponent_eq] at h

theorem ambient_count_floor_scale {k d : ℕ} {v : Configuration (k + 1) d}
    (hrep : KitaokaRepresentationEstimate v) :
    ∃ c σ : ℝ, 0 < c ∧ 0 < σ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ^ d * (⌊σ * N⌋₊ : ℝ) ^ (k * d - 2 * ((k + 1).choose 2)) ≤
        configurationCount v ⌊σ * N⌋₊ (integerBox d N) := by
  obtain ⟨c, σ, hc, hσ, _, N₀, h⟩ := ambient_count_floor_scale_bounded hrep
  exact ⟨c, σ, hc, hσ, N₀, h⟩

/-- The representation theorem cited by the manuscript, restricted to the
nondegenerate integer Gram matrices and dimensions needed here. -/
def KitaokaRepresentationTheorem : Prop :=
  ∀ k d : ℕ, 2 ≤ k → 4 * (k + 1) + 4 ≤ d → ∀ v : Configuration (k + 1) d,
    nondegenerate v → KitaokaRepresentationEstimate v

end SimplexDensity
