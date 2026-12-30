import LottTheorems.Simplex.Cut
import LottTheorems.Simplex.Arithmetic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Character orthogonality and the exact norm of the complete cut (§8.2).
The row and column index sets need not have equal cardinality. -/

noncomputable section
open scoped Classical
open Finset Fintype WithLp
open scoped ComplexConjugate

namespace LottTheorems.Simplex

variable {q : ℕ} [NeZero q] {S T : Type*} [Fintype S] [Fintype T]

/-- Characters of the full finite frequency space, with the positive Fourier convention. -/
def dotChar (u x : S → ZMod q) : ℂ := ZMod.stdAddChar (∑ i, u i * x i)

theorem dotChar_orthogonal [DecidableEq S] (u v : S → ZMod q) :
    ∑ x, conj (dotChar u x) * dotChar v x =
      if v = u then (Fintype.card (S → ZMod q) : ℂ) else 0 := by
  classical
  have hc (t : ZMod q) : conj (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
    change conj (ZMod.toCircle t : ℂ) = ↑(ZMod.toCircle (-t))
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  have hs (s : Finset S) (g : S → ZMod q) :
      ZMod.stdAddChar (∑ i ∈ s, g i) = ∏ i ∈ s, ZMod.stdAddChar (g i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]
  have hprod (x : S → ZMod q) : conj (dotChar u x) * dotChar v x =
      ∏ i, ZMod.stdAddChar ((v i - u i) * x i) := by
    simp only [dotChar, hc, ← AddChar.map_add_eq_mul, ← hs]
    congr 1
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    abel
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : S) (z : ZMod q) => ZMod.stdAddChar ((v i-u i)*z))]
  have h1 (a : ZMod q) : (∑ x : ZMod q, ZMod.stdAddChar (a * x)) =
      if a = 0 then (q : ℂ) else 0 := by
    by_cases ha : a = 0 <;> simpa [ha, mul_comm a] using AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar q)
  simp_rw [h1]
  split_ifs with he
  · subst v
    simp [Fintype.card_pi]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [sub_ne_zero.mpr hi])

/-- Parseval for a finite family of pairwise orthogonal frequency columns. -/
theorem cutL2_orthogonal_synthesis {X I : Type*} [Fintype X] [Fintype I]
    [DecidableEq I] (U : Matrix X I ℂ) (c : ℝ)
    (hU : ∀ i j, ∑ x, conj (U x i) * U x j = if j = i then (c : ℂ) else 0)
    (g : I → ℂ) : cutL2 (U.mulVec g) ^ 2 = c * cutL2 g ^ 2 := by
  classical
  apply Complex.ofReal_injective
  have hs (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  simp only [cutL2_sq, Complex.ofReal_sum, Complex.ofReal_mul, hs,
    Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  calc
    (∑ x, ∑ j, ∑ i, (conj (U x i) * conj (g i)) * (U x j * g j)) =
        ∑ j, ∑ i, (∑ x, conj (U x i) * U x j) * (conj (g i) * g j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
      congr 1 with i
      congr 1 with x
      ring
    _ = _ := by simp [hU, ite_mul]

/-- The complete character kernel. In the paper the input matrix is minus twice
the crossing-edge matrix. Negating that matrix preserves its image size. -/
def completeCutKernel (M : Matrix S T (ZMod q)) :
    Matrix (S → ZMod q) (T → ZMod q) ℂ := fun x y => dotChar (M.mulVec y) x

private theorem fiber_sum_sq_le {Y : Type*} [Fintype Y] (f : Y → ℂ) :
    ‖∑ y, f y‖ ^ 2 ≤ Fintype.card Y * ∑ y, ‖f y‖ ^ 2 := by
  calc
    _ ≤ (∑ y, ‖f y‖) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ _ := by simpa using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Y => (1 : ℝ)) (fun i => ‖f i‖)

/-- An orthogonal Fourier matrix with every column repeated exactly r times
has squared operator norm c r. Equality is attained at the constant input. -/
theorem cutOpNorm_sq_repeat {X I Y : Type*} [Fintype X] [Fintype I] [Fintype Y]
    [Nonempty Y] [DecidableEq I] (U : Matrix X I ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hU : ∀ i j, ∑ x, conj (U x i) * U x j = if j = i then (c : ℂ) else 0)
    (φ : Y → I) (r : ℕ) (hr : ∀ i, Fintype.card {y // φ y = i} = r) :
    cutOpNorm (fun x y => U x (φ y) : Matrix X Y ℂ) ^ 2 = c * r := by
  classical
  let K : Matrix X Y ℂ := fun x y => U x (φ y)
  let compress (f : Y → ℂ) (i : I) := ∑ y : {y // φ y = i}, f y.val
  have hnorm (f : Y → ℂ) : cutL2 (K.mulVec f) ^ 2 = c * ∑ i, ‖compress f i‖ ^ 2 := by
    have he : K.mulVec f = U.mulVec (compress f) := by
      funext x
      simp only [K, compress, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [← Fintype.sum_fiberwise φ (fun y => U x (φ y) * f y)]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by rw [y.property]
    rw [he, cutL2_orthogonal_synthesis U c hU, cutL2_sq]
  have hupper (f : Y → ℂ) : cutL2 (K.mulVec f) ^ 2 ≤ (c * r) * cutL2 f ^ 2 := by
    rw [hnorm, mul_assoc, cutL2_sq, ← Fintype.sum_fiberwise φ (fun y => ‖f y‖ ^ 2)]
    apply mul_le_mul_of_nonneg_left _ hc
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [hr] using fiber_sum_sq_le (fun y : {y // φ y = i} => f y.val)
  have hcr : 0 ≤ c * r := by positivity
  have hb : cutOpNorm K ≤ Real.sqrt (c*r) := by
    refine cutOpNorm_le _ (Real.sqrt_nonneg _) fun f => ?_
    apply (sq_le_sq₀ (cutL2_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (cutL2_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hcr]
    exact hupper f
  have hf : 0 < cutL2 (fun _ : Y => (1 : ℂ)) := by
    have ha := cutL2_sq (fun _ : Y => (1 : ℂ))
    simp at ha
    have hcard : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith [cutL2_nonneg (fun _ : Y => (1 : ℂ))]
  have hcard : Fintype.card Y = Fintype.card I * r := by
    have hh := Fintype.card_congr (Equiv.sigmaFiberEquiv φ)
    simpa [Fintype.card_sigma, hr] using hh.symm
  have hcst : cutL2 (K.mulVec (fun _ : Y => 1)) ^ 2 =
      (c*r) * cutL2 (fun _ : Y => (1 : ℂ)) ^ 2 := by
    rw [hnorm, cutL2_sq]
    simp [compress, hr, hcard]
    ring
  have hb' := pow_le_pow_left₀ (cutL2_nonneg _) (cutL2_mulVec_le K (fun _ => (1 : ℂ))) 2
  rw [hcst, mul_pow] at hb'
  apply le_antisymm
  · exact (pow_le_pow_left₀ (cutOpNorm_nonneg K) hb 2).trans_eq (Real.sq_sqrt hcr)
  · exact le_of_mul_le_mul_right hb' (sq_pos_of_pos hf)

/-- Passing from counting measure to normalized counting measure divides the
kernel's counting-measure operator norm by the geometric mean of the two
space sizes. This includes the averaging factor in the definition of K. -/
def normalizedCutOpNorm {X Y : Type*} [Fintype X] [Fintype Y] (K : Matrix X Y ℂ) : ℝ :=
  cutOpNorm K / Real.sqrt ((Fintype.card X : ℝ) * Fintype.card Y)

/-- The exact normalized norm, in squared form, for an arbitrary group
homomorphism into the coordinate frequency space. -/
theorem completeFourierNorm_sq [DecidableEq S] {G : Type*} [AddGroup G] [Fintype G]
    (A : G →+ (S → ZMod q)) :
    normalizedCutOpNorm (fun x y => dotChar (A y) x : Matrix (S → ZMod q) G ℂ) ^ 2 =
      (Nat.card A.range : ℝ)⁻¹ := by
  classical
  let U : Matrix (S → ZMod q) A.range ℂ := fun x i => dotChar i.val x
  let φ := A.rangeRestrict
  let r := Fintype.card φ.ker
  have hr (i : A.range) : Fintype.card {y // φ y = i} = r := by
    exact Fintype.card_congr (AddMonoidHom.fiberEquivKerOfSurjective A.rangeRestrict_surjective i)
  have horth (i j : A.range) : ∑ x, conj (U x i) * U x j =
      if j = i then (Fintype.card (S → ZMod q) : ℂ) else 0 := by
    simpa only [U, Subtype.val_inj] using dotChar_orthogonal i.val j.val
  have hraw := cutOpNorm_sq_repeat U (Fintype.card (S → ZMod q)) (by positivity)
    (by simpa using horth) φ r hr
  have hcard : (Fintype.card G : ℝ) = Nat.card A.range * (r : ℝ) := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv φ)
    have he : Fintype.card G = Fintype.card A.range * r := by
      simpa only [Fintype.card_sigma, hr, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
        using h.symm
    rw [Nat.card_eq_fintype_card, he, Nat.cast_mul]
  have hpos : (0 : ℝ) < Fintype.card (S → ZMod q) * (Fintype.card G : ℝ) := by positivity
  have hA : (0 : ℝ) < Nat.card A.range := Nat.cast_pos.mpr Nat.card_pos
  change (cutOpNorm (fun x y => U x (φ y) : Matrix _ _ ℂ) / Real.sqrt ((Fintype.card (S → ZMod q) : ℝ) * Fintype.card G))^2 = _
  rw [div_pow, Real.sq_sqrt hpos.le]
  calc
    _ = ((Fintype.card (S → ZMod q) : ℝ)*r) / ((Fintype.card (S → ZMod q) : ℝ)*Fintype.card G) := congrArg (fun t : ℝ => t / _) hraw
    _ = _ := ?_
  rw [div_eq_iff hpos.ne', hcard]
  field_simp
  <;> ring

/-- Lemma 8.2 for one spatial coordinate, with arbitrary rectangular sizes,
composite modulus, and a possibly singular matrix. -/
theorem completeCutNorm_sq (M : Matrix S T (ZMod q)) :
    normalizedCutOpNorm (completeCutKernel M) ^ 2 = (matrixImageCard M : ℝ)⁻¹ :=
  completeFourierNorm_sq M.mulVecLin.toAddMonoidHom

/-- The matrix acts independently in each spatial coordinate. The target uses
a product index so the full Fourier transform is a single `dotChar`. -/
def completeCutCoordMap (D : Type*) (M : Matrix S T (ZMod q)) :
    (D → T → ZMod q) →+ (D × S → ZMod q) where
  toFun y x := M.mulVec (y x.1) x.2
  map_zero' := by ext x; simp
  map_add' y z := by ext x; simp [Matrix.mulVec_add]

omit [NeZero q] [Fintype S] in
/-- All image coordinates may be selected independently. -/
theorem card_completeCutCoordMap_range (D : Type*) [Fintype D] (M : Matrix S T (ZMod q)) :
    Nat.card (completeCutCoordMap D M).range = matrixImageCard M ^ Fintype.card D := by
  classical
  let E : (completeCutCoordMap D M).range ≃ (D → Set.range M.mulVec) :=
    { toFun := fun x d => ⟨fun i => x.val (d,i), by
        obtain ⟨y, hy⟩ := x.property
        exact ⟨y d, funext fun i => congrFun hy (d,i)⟩⟩
      invFun := fun y => ⟨fun x => (y x.1).val x.2, by
        choose f hf using fun d => (y d).property
        exact ⟨f, funext fun x => congrFun (hf x.1) x.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr E, Nat.card_fun, Nat.card_eq_fintype_card (α := D)]
  rfl

set_option maxHeartbeats 1600000 in
/-- Lemma 8.2 in arbitrary spatial dimension. The squared norm is
`|im M|⁻ᵈ` for the full character kernel, including composite moduli. -/
theorem completeCutNorm_sq_dim (D : Type*) [Fintype D] (M : Matrix S T (ZMod q)) :
    normalizedCutOpNorm (fun x y => dotChar (completeCutCoordMap D M y) x :
      Matrix (D × S → ZMod q) (D → T → ZMod q) ℂ) ^ 2 =
      ((matrixImageCard M : ℝ) ^ Fintype.card D)⁻¹ := by
  have hh := completeFourierNorm_sq (completeCutCoordMap D M)
  rw [card_completeCutCoordMap_range, Nat.cast_pow] at hh
  exact hh

omit [NeZero q] [Fintype S] in
/-- Negating a matrix reparametrizes its image by negating the input. -/
theorem matrixImageCard_neg (M : Matrix S T (ZMod q)) :
    matrixImageCard (-M) = matrixImageCard M := by
  have he : Set.range (-M).mulVec = Set.range M.mulVec := by
    ext x
    constructor <;> rintro ⟨y, rfl⟩ <;> exact ⟨-y, by simp only [Matrix.mulVec_neg, Matrix.neg_mulVec, neg_neg]⟩
  simp only [matrixImageCard, he]

/-- The form of Lemma 8.2 used on the major arcs. M denotes twice the
crossing-edge matrix and the phase contains its negative. -/
theorem completeCutNorm_dim (D : Type*) [Fintype D] (M : Matrix S T (ZMod q)) :
    normalizedCutOpNorm (fun x y => dotChar (completeCutCoordMap D (-M) y) x :
      Matrix (D × S → ZMod q) (D → T → ZMod q) ℂ) =
        (matrixImageCard M : ℝ) ^ (-(Fintype.card D : ℝ) / 2) := by
  have hM : 0 ≤ (matrixImageCard M : ℝ) := by positivity
  refine (sq_eq_sq₀ (div_nonneg (cutOpNorm_nonneg _) (Real.sqrt_nonneg _))
    (Real.rpow_nonneg hM _)).mp ?_
  have hh := completeCutNorm_sq_dim D (-M)
  rw [matrixImageCard_neg] at hh
  apply hh.trans
  rw [← Real.rpow_mul_natCast hM,
    show -(Fintype.card D : ℝ) / 2 * (↑(2 : ℕ) : ℝ) = -(Fintype.card D : ℝ) by norm_num,
    Real.rpow_neg hM, Real.rpow_natCast]

end LottTheorems.Simplex
