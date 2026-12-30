import Progressions.AxisAverage

/-! The bounded-input Cauchy–Schwarz split for the shift averages.
All samples are uniform on finite types. In particular a difference side uses
the entire product of the two sample types, preserving multiplicities. -/

open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BoundedSplit
open GCS Axis

variable {G I J S U : Type*} [Fintype G] [AddCommGroup G]
  [Fintype I] [Fintype J] [DecidableEq J] [Fintype S] [Fintype U]

/-- Jensen for the dyadic exponents, including exponent one and signed inputs. -/
theorem dyadic_jensen [Nonempty I] (n : ℕ) (F : I → ℝ) :
    average F ^ (2^n : ℕ) ≤ average (fun i => F i ^ (2^n : ℕ)) := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    have hs : average F ^ 2 ≤ average (fun i => F i ^ 2) := by
      simpa only [mul_one,one_pow,average_const] using av_cs F (fun _ => 1)
    simp only [Nat.pow_succ',pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hs _).trans (ih (fun i => F i ^ 2))

/-- The unrooted expression for the box power, allowing zero sides. -/
def power (C : J → S → G) (f : G → ℝ) :=
  cubeForm (otherCornerShift C) (fun _ => f)

def delta (f : G → ℝ) (u x : G) := f x * f (x + u)
def diff (A : U → G) (t : U × U) := A t.2 - A t.1

omit [Fintype G] in
theorem delta_bound (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) (u x : G) :
    |delta f u x| ≤ 1 := by
  rw [delta,abs_mul]
  exact (mul_le_mul (hf x) (hf (x+u)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem power_nonneg [Nonempty J] (C : J → S → G) (f : G → ℝ) :
    0 ≤ power C f := by
  obtain ⟨j⟩ := ‹Nonempty J›
  let D := fun y : J → S => ∑ k, C k (y k)
  change 0 ≤ cube D (overwrite j false (fun _ => f))
  rw [reflected]
  exact average_nonneg _ fun _ => sq_nonneg _

theorem norm_power [Nonempty J] (C : J → S → G) (f : G → ℝ) :
    cubeNorm (otherCornerShift C) f ^ (2^Fintype.card J : ℕ) = power C f := by
  have hc : Fintype.card (Bits J) = 2 ^ Fintype.card J := by simp [Bits]
  rw [← hc,cubeNorm_pow_card]
  exact abs_of_nonneg (power_nonneg C f)

theorem power_translate (C : J → S → G) (f : G → ℝ) (a : G) :
    power C (fun x => f (x + a)) = power C f := by
  unfold power cubeForm
  congr 1
  funext t
  rw [← average_add_left a (fun x => ∏ v, f (x + otherCornerShift C t v))]
  simp only [add_comm _ a,add_assoc]

/-- Freeze the distinguished side of the existing finite-multiset box power. -/
theorem freeze (A : U → G) (C : J → S → G) (f : G → ℝ) :
    boxPower (uniformWeight U) A C f =
      average (fun t => power C (delta f (diff A t))) := by
  cases Subsingleton.elim (Classical.decEq J) ‹DecidableEq J›
  let : DecidableEq J := Classical.decEq J
  rw [boxPower_eq_cube]
  unfold power cubeForm
  rw [average_comm (fun t s => average (fun x =>
    ∏ v, delta f (diff A t) (x + otherCornerShift C s v)))]
  congr 1
  funext s
  rw [av_prod]
  congr 1
  funext a
  congr 1
  funext b
  rw [← average_add_left (A a) (fun x =>
    ∏ v, delta f (diff A (a,b)) (x + otherCornerShift C s v))]
  congr 1
  funext x
  rw [vertex_product_eq]
  unfold cornerProduct delta diff
  rw [prod_mul_distrib]
  congr 1
  · apply prod_congr rfl
    intro v _
    rw [add_comm (A a) x]
  · apply prod_congr rfl
    intro v _
    congr 1
    dsimp
    abel

def origin (J : Type*) : Bits J := fun _ => false

/-- The off-root product left after removing the single factor `f x`. -/
def probe (C : J → S → G) (f : G → ℝ) (u x : G) :=
  f (x + u) * rerootedDual (otherCornerShift C) (origin J) (fun _ => delta f u) x

theorem power_probe (C : J → S → G) (f : G → ℝ) (u : G) :
    power C (delta f u) = average (fun x => f x * probe C f u x) := by
  rw [power,← pairing_rerooted_eq_cube _ (origin J)]
  simp only [probe,delta,mul_assoc]

/-- First square in the ambient group. The two full parameter samples are
independent, including both the labels and the first-side differences. -/
theorem first_square (C : I → J → S → G) (u : I → G) (f : G → ℝ)
    (hf : ∀ x, |f x| ≤ 1) :
    (average (fun i => power (C i) (delta f (u i)))) ^ 2 ≤
      average (fun a : Bool → I => average (fun x =>
        ∏ b, probe (C (a b)) f (u (a b)) x)) := by
  let P := fun x i => probe (C i) f (u i) x
  have hs : average (fun x => f x ^ 2) ≤ 1 := by
    rw [← average_const (X := G) 1]
    exact average_mono fun x => (sq_le_one_iff_abs_le_one _).mpr (hf x)
  simp_rw [power_probe]
  rw [average_comm]
  simp_rw [average_const_mul]
  apply (av_cs f (fun x => average (P x))).trans
  apply (mul_le_of_le_one_left (average_nonneg _ fun _ => sq_nonneg _) hs).trans_eq
  rw [average_comm (fun a : Bool → I => fun x => ∏ b, P x (a b))]
  congr 1
  funext x
  rw [← prod_average (fun _ : Bool => P x)]
  simp

/-- Independent copies of the remaining sides, retaining both blocks. -/
def copies (C : Bool → J → S → G) (k : Bool × J) := C k.1 k.2

def pairedShift (C : Bool → J → S → G) (t : Bool → Samples J S)
    (v : Bool → Bits J) :=
  ∑ b, otherCornerShift (C b) (t b) (v b)

theorem paired_transport (C : Bool → J → S → G) (F : (Bool → Bits J) → G → ℝ) :
    cubeForm (pairedShift C) F =
      cube (fun y : Bool × J → S => ∑ k, copies C k (y k))
        (fun v => F (Equiv.curry _ _ Bool v)) := by
  apply GCS.transport _ (Equiv.curry Bool J Bool) (Equiv.curry _ _ (Bool → S))
  intro t v
  rw [Fintype.sum_prod_type]
  rfl

theorem paired_power (C : Bool → J → S → G) (f : G → ℝ) :
    cubeForm (pairedShift C) (fun _ => f) = power (copies C) f :=
  paired_transport C (fun _ => f)

theorem paired_gcs (C : Bool → J → S → G) (F : (Bool → Bits J) → G → ℝ) :
    |cubeForm (pairedShift C) F| ≤ ∏ v, cubeNorm (pairedShift C) (F v) := by
  let D := fun y : Bool × J → S => ∑ k, copies C k (y k)
  apply gcs_equiv D (Equiv.curry _ _ Bool) (Equiv.curry _ _ (Bool → S))
  intro t v
  unfold D
  rw [Fintype.sum_prod_type]
  rfl

/-- Expand the two faces, carrying their own shifts and their own test
functions. Only at their common vertex does the root function appear. -/
theorem paired_faces (C : Bool → J → S → G) (F : G → ℝ)
    (P : Bool → Bits J → G → ℝ) :
    average (fun x => F x * ∏ b, rerootedDual (otherCornerShift (C b)) (origin J) (P b) x) =
      cubeForm (pairedShift C) (tuple (origin J) F P) := by
  unfold rerootedDual cubeForm
  simp_rw [prod_average (fun b t => ∏ v ∈ univ.erase (origin J),
    P b v (_ + (otherCornerShift (C b) t v - otherCornerShift (C b) t (origin J)))),
    ← average_const_mul]
  rw [average_comm]
  congr 1
  funext t
  rw [← average_rooted_cube_eq _ (base (origin J) Bool)]
  congr 1
  funext x
  exact (tuple_product (origin J)
    (fun p : Bool × Samples J S => otherCornerShift (C p.1) p.2)
    F P (fun b => (b,t b)) x).symm

/-- Gowers–Cauchy–Schwarz on the two blocks, with only bounded off-root
inputs. If both blocks are empty there is exactly one vertex. -/
theorem paired_bound [Nonempty S] (C : Bool → J → S → G) (F : G → ℝ)
    (P : Bool → Bits J → G → ℝ) (hP : ∀ b v, v ≠ origin J → ∀ x, |P b v x| ≤ 1) :
    (cubeForm (pairedShift C) (tuple (origin J) F P)) ^ (2^(2 * Fintype.card J) : ℕ)
      ≤ power (copies C) F := by
  rw [← paired_power]
  rcases isEmpty_or_nonempty J with hJ | hJ
  · have hs : tuple (origin J) F P = fun _ => F := by
      funext u
      exact (congrArg (tuple (origin J) F P)
        (Subsingleton.elim u (base (origin J) Bool))).trans (tuple_base _ _ _)
    simp only [Fintype.card_eq_zero,mul_zero,pow_zero,pow_one,hs,le_refl]
  have hb : |cubeForm (pairedShift C) (tuple (origin J) F P)| ≤ cubeNorm (pairedShift C) F := by
    apply (paired_gcs C _).trans
    rw [← mul_prod_erase _ _ (mem_univ (base (origin J) Bool)),tuple_base]
    apply mul_le_of_le_one_right (cubeNorm_nonneg _ _)
    apply prod_le_one (fun _ _ => cubeNorm_nonneg _ _)
    intro v hv
    rw [← cubeNorm_one (pairedShift C)]
    exact cubeNorm_mono_abs _ _ _ (tuple_bound _ _ _ hP v (mem_erase.mp hv).1)
  have hc : Fintype.card (Bool → Bits J) = 2^(2 * Fintype.card J) := by
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,← pow_mul,mul_comm]
  rw [← hc]
  apply (le_abs_self _).trans
  rw [abs_pow]
  apply (pow_le_pow_left₀ (abs_nonneg _) hb _).trans_eq
  rw [cubeNorm_pow_card,paired_power]
  exact abs_of_nonneg (power_nonneg _ _)

/-- After translating the common vertex by the lower shift, its two
factors are exactly the multiplicative difference with shift `u₁ - u₀`. -/
theorem probe_bound [Nonempty S] (C : Bool → J → S → G) (u : Bool → G) (f : G → ℝ)
    (hf : ∀ x, |f x| ≤ 1) :
    (average (fun x => ∏ b, probe (C b) f (u b) x)) ^ (2^(2 * Fintype.card J) : ℕ) ≤
      power (copies C) (delta f (u true - u false)) := by
  let F := fun x => ∏ b, f (x + u b)
  let P := fun b (_ : Bits J) => delta f (u b)
  have hF : F = fun x => delta f (u true - u false) (x + u false) := by
    funext x
    unfold F delta
    rw [Fintype.prod_bool,mul_comm]
    congr 2
    abel
  simp only [probe,prod_mul_distrib]
  rw [paired_faces C F P]
  apply (paired_bound C F P (fun _ _ _ => delta_bound f hf _)).trans_eq
  rw [hF,power_translate]

/-- The split before collecting the two pairs of independent first-side
samples. The displacement `u` may be arbitrary at this stage. -/
theorem split_displacements [Nonempty I] [Nonempty S]
    (C : I → J → S → G) (u : I → G) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (average (fun i => power (C i) (delta f (u i)))) ^ (2^(2 * Fintype.card J + 1) : ℕ) ≤
      average (fun a : Bool → I =>
        power (copies (fun b => C (a b))) (delta f (u (a true) - u (a false)))) := by
  rw [Nat.pow_succ',pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) (first_square C u f hf) _).trans
  apply (dyadic_jensen _ _).trans
  exact average_mono fun a => probe_bound (fun b => C (a b)) (fun b => u (a b)) f hf

/-- A sample from the difference multiset. Repeated values are retained. -/
def difference (A : Bool → U → G) (t : U × U) := A true t.2 - A false t.1

/-- Swap the roles of the block index and the sample index. -/
def regroup (U : Type*) : (Bool → U × U) ≃ (U × U) × (U × U) :=
  (Equiv.boolArrowEquivProd _).trans (Equiv.prodProdProdComm _ _ _ _)

omit [Fintype U] [Fintype G] in
theorem regroup_diff (A : Bool → U → G) (t : Bool → U × U) :
    diff (difference A) (regroup U t) = diff (A true) (t true) - diff (A false) (t false) := by
  change (A true (t true).2 - A false (t false).2) -
    (A true (t true).1 - A false (t false).1) = _
  unfold diff
  abel

/-- Equation (2). Split a single uniform label into two independent labels.
The first side becomes the difference multiset and every other dependent
side is copied. This includes the case with no other dependent sides. -/
theorem split [Nonempty I] [Nonempty U] [Nonempty S]
    (A : I → U → G) (C : I → J → S → G) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (average (fun i => boxPower (uniformWeight U) (A i) (C i) f)) ^
      (2^(2 * Fintype.card J + 1) : ℕ) ≤
    average (fun a : Bool → I => boxPower (uniformWeight (U × U))
      (difference (fun b => A (a b))) (copies (fun b => C (a b))) f) := by
  let D := fun p : I × U × U => C p.1
  let u := fun p : I × U × U => diff (A p.1) p.2
  have h := split_displacements D u f hf
  rw [av_prod] at h
  simp_rw [freeze]
  apply h.trans_eq
  let e := (Equiv.arrowProdEquivProdArrow Bool (fun _ => I) (fun _ => U × U)).symm
  rw [← average_equiv e,av_prod]
  congr 1
  funext a
  rw [← average_equiv (regroup U)]
  simp only [regroup_diff]
  rfl

section Frozen
variable {X K R : Type*} [Fintype X] [Fintype K] [DecidableEq K] [Fintype R]

/-- Freeze any other labels and any auxiliary random parameters, then restore
them with Jensen. The bounded function and both sets of sides may depend on
the frozen data. The same frozen data occurs in both children. -/
theorem split_conditional [Nonempty X] [Nonempty I] [Nonempty U] [Nonempty S]
    (A : X → I → U → G) (C : X → I → J → S → G) (F : X → G → ℝ)
    (hF : ∀ z x, |F z x| ≤ 1) :
    (average (fun z => average (fun i => boxPower (uniformWeight U)
      (A z i) (C z i) (F z)))) ^ (2^(2 * Fintype.card J + 1) : ℕ) ≤
    average (fun z => average (fun a : Bool → I => boxPower (uniformWeight (U × U))
      (difference (fun b => A z (a b))) (copies (fun b => C z (a b))) (F z))) :=
  (dyadic_jensen _ _).trans (average_mono fun z => split (A z) (C z) (F z) (hF z))

/-- The frozen product, before translating its lower vertex to the origin. -/
def frozen (D : K → R → G) (t : Samples K R) (f : G → ℝ) :=
  cornerProduct f (otherCornerShift D t)

omit [Fintype G] [Fintype R] in
theorem frozen_bound (D : K → R → G) (t : Samples K R) (f : G → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (x : G) : |frozen D t f x| ≤ 1 := by
  rw [frozen,cornerProduct,abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => hf _

omit [Fintype G] [Fintype S] in
theorem freeze_product (C : J → S → G) (D : K → S → G)
    (s : Samples J S) (t : Samples K S) (f : G → ℝ) :
    cornerProduct f (otherCornerShift (Sum.elim C D)
      ((Equiv.sumArrowEquivProdArrow J K (Bool → S)).symm (s,t))) =
    cornerProduct (frozen D t f) (otherCornerShift C s) := by
  funext x
  unfold frozen cornerProduct
  rw [← Equiv.prod_comp (Equiv.sumArrowEquivProdArrow J K Bool).symm
    (fun v => f (x + otherCornerShift (Sum.elim C D)
      ((Equiv.sumArrowEquivProdArrow J K (Bool → S)).symm (s,t)) v)),Fintype.prod_prod_type]
  apply prod_congr rfl
  intro v _
  apply prod_congr rfl
  intro w _
  simp only [otherCornerShift,Fintype.sum_sum_type,
    Equiv.sumArrowEquivProdArrow_symm_apply_inl,Equiv.sumArrowEquivProdArrow_symm_apply_inr,
    Sum.elim_inl,Sum.elim_inr,add_assoc]

theorem power_energy (A : U → G) (C : J → S → G) (f : G → ℝ) :
    boxPower (uniformWeight U) A C f =
      average (fun s : Samples J S => cubeEnergy (uniformWeight U) A f (otherCornerShift C s)) := by
  cases Subsingleton.elim (Classical.decEq J) ‹DecidableEq J›
  rfl

/-- A literal concatenation of two lists of sides agrees with averaging
the first box power against the products from the second list. -/
theorem freeze_sides (A : U → G) (C : J → S → G) (D : K → S → G) (f : G → ℝ) :
    boxPower (uniformWeight U) A (Sum.elim C D) f =
      average (fun t => boxPower (uniformWeight U) A C (frozen D t f)) := by
  rw [power_energy,← average_equiv (Equiv.sumArrowEquivProdArrow J K (Bool → S)).symm,
    av_prod,average_comm]
  simp_rw [power_energy]
  congr 1
  funext t
  congr 1
  funext s
  simp only [cubeEnergy,directionAverage,freeze_product]

/-- Equation (2) with arbitrary additional sides that are independent
of the split label. Their number does not enter the exponent. -/
theorem split_frozen [Nonempty I] [Nonempty U] [Nonempty S]
    (A : I → U → G) (C : I → J → S → G) (D : K → S → G)
    (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (average (fun i => boxPower (uniformWeight U) (A i) (Sum.elim (C i) D) f)) ^
      (2^(2 * Fintype.card J + 1) : ℕ) ≤
    average (fun a : Bool → I => boxPower (uniformWeight (U × U))
      (difference (fun b => A (a b))) (Sum.elim (copies (fun b => C (a b))) D) f) := by
  simp_rw [freeze_sides]
  rw [average_comm,average_comm (fun a : Bool → I => fun t =>
    boxPower (uniformWeight (U × U)) (difference (fun b => A (a b)))
      (copies (fun b => C (a b))) (frozen D t f))]
  exact split_conditional (fun _ => A) (fun _ => C)
    (fun t => frozen D t f) (fun t => frozen_bound D t f hf)

end Frozen
end Progressions.BoundedSplit
