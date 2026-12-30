import Progressions.BoundedAffine

/-! Iterate the one-parameter split using the two independent child labels.
The sibling directions are frozen during each recursive estimate. -/

open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BoundedSplit
open GCS

variable {G I J K L S U V : Type*} [Fintype G] [AddCommGroup G]
  [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L] [Fintype S] [Nonempty S] [Fintype U] [Nonempty U]
  [Fintype V] [Nonempty V] {n : ℕ} {ε : ℝ}

theorem pow_loss {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 1)
    (hy' : y ≤ 1) (hε : 0 ≤ ε) (h : x ≤ y + ε) (m : ℕ) :
    x^m ≤ y^m + m*ε := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hym : 0 ≤ y^m := pow_nonneg hy _
    have hy1 : y^m ≤ 1 := pow_le_one₀ hy hy'
    rw [pow_succ,pow_succ,Nat.cast_succ]
    calc
      _ ≤ (y^m + m*ε)*x := mul_le_mul_of_nonneg_right ih hx
      _ = y^m*x + m*ε*x := add_mul _ _ _
      _ ≤ y^m*(y+ε) + m*ε*1 := add_le_add (mul_le_mul_of_nonneg_left h hym)
        (mul_le_mul_of_nonneg_left hx' (by positivity))
      _ ≤ y^m*y + (m+1)*ε := by nlinarith [mul_le_mul_of_nonneg_right hy1 hε]

theorem dyadic_loss {x y : ℝ} (hx : n = 0 ∨ 0 ≤ x) (hx' : x ≤ 1)
    (hy' : |y| ≤ 1) (hε : 0 ≤ ε) (h : x ≤ y + ε) :
    x^(2^n : ℕ) ≤ y^(2^n : ℕ) + (2:ℝ)^n*ε := by
  cases n with
  | zero => simpa
  | succ n =>
    have hp : 0 ≤ x := hx.resolve_left (Nat.succ_ne_zero n)
    have hh := pow_loss hp (abs_nonneg _) hx' hy' hε
      (h.trans (add_le_add_left (le_abs_self y) ε)) (2^(n+1))
    simp only [Nat.cast_pow,Nat.cast_ofNat] at hh
    have he : |y|^(2^(n+1) : ℕ) = y^(2^(n+1) : ℕ) := by
      rw [Nat.pow_succ',pow_mul,pow_mul,sq_abs]
    rwa [he] at hh

/-- A pair of lists may have unrelated sample types. -/
def joint (C : J → S → G) (D : K → U → G) (f : G → ℝ) :=
  average (fun t => power C (frozen D t f))

omit [Nonempty S] [Nonempty U] in
theorem joint_comm (C : J → S → G) (D : K → U → G) (f : G → ℝ) :
    joint C D f = joint D C f := by
  unfold joint power cubeForm
  rw [average_comm]
  congr 1
  funext s
  congr 1
  funext t
  congr 1
  funext x
  unfold frozen cornerProduct
  rw [prod_comm]
  exact prod_congr rfl fun v _ => prod_congr rfl fun w _ => by rw [add_right_comm]

omit [Nonempty S] in
theorem power_copies (C : Bool → J → S → G) (f : G → ℝ) :
    power (copies C) f = joint (C true) (C false) f := by
  rw [← paired_power,joint]
  unfold power cubeForm
  rw [← average_equiv (Equiv.boolArrowEquivProd _).symm,av_prod]
  congr 1
  funext s
  congr 1
  funext t
  congr 1
  funext x
  rw [← Equiv.prod_comp (Equiv.boolArrowEquivProd _).symm
    (fun v => f (x + pairedShift C ((Equiv.boolArrowEquivProd _).symm (s,t)) v)),
    Fintype.prod_prod_type,prod_comm]
  unfold frozen cornerProduct
  apply prod_congr rfl
  intro v _
  apply prod_congr rfl
  intro w _
  rw [pairedShift,Fintype.sum_bool,← add_assoc]
  rfl

theorem joint_unit (C : J → S → G) (D : K → U → G) (f : G → ℝ)
    (hf : ∀ x, |f x| ≤ 1) : |joint C D f| ≤ 1 :=
  abs_average_le_one _ fun _ => abs_power_le_one _ _ (frozen_bound _ _ _ hf)

/-- A bounded-input estimate stable under adding fixed directions. -/
def Transfers (C : I → J → S → G) (D : K → U → G) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ f : G → ℝ, (∀ x, |f x| ≤ 1) →
    (average (fun i => power (C i) f)) ^ (2^n : ℕ) ≤ power D f + ε

omit [Nonempty I] [Nonempty S] [Nonempty U] in
theorem Transfers.frozen {C : I → J → S → G} {D : K → U → G}
    (h : Transfers C D n ε) (E : L → V → G) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (average (fun i => joint (C i) E f)) ^ (2^n : ℕ) ≤ joint D E f + ε := by
  unfold joint
  rw [average_comm,← average_const (X := Samples L V) ε,← average_add]
  apply (dyadic_jensen _ _).trans
  exact average_mono fun t => h _ (frozen_bound E t f hf)

/-- Carry out the two independent recursive calls. Apply the first
estimate with the second label and its sides held fixed, then the second
with the resulting fixed directions held fixed. -/
theorem Transfers.twice {C : I → J → S → G} {D : K → U → G}
    (h : Transfers C D n ε) (hε : 0 ≤ ε) :
    Transfers (fun t : Bool → I => copies (fun b => C (t b))) (copies (fun _ => D))
      (n+n) (((2:ℝ)^n+1)*ε) := by
  intro f hf
  rw [← average_equiv (Equiv.boolArrowEquivProd I).symm,av_prod]
  simp_rw [power_copies]
  let x := average (fun i => average (fun j => joint (C j) (C i) f))
  let y := average (fun i => joint D (C i) f)
  have h₁ : x ^ (2^n : ℕ) ≤ y + ε := by
    apply (dyadic_jensen _ _).trans
    rw [← average_const (X := I) ε,← average_add]
    exact average_mono fun i => h.frozen (C i) f hf
  have h₂ : y ^ (2^n : ℕ) ≤ joint D D f + ε := by
    unfold y
    simp_rw [joint_comm D (C _) f]
    exact h.frozen D f hf
  have h₃ : n = 0 ∨ 0 ≤ x ^ (2^n : ℕ) := by
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      right
      rw [Nat.pow_succ',pow_mul]
      exact pow_nonneg (sq_nonneg _) _
  have hx : |x| ≤ 1 :=
    abs_average_le_one _ fun _ => abs_average_le_one _ fun _ => joint_unit _ _ _ hf
  have hy : |y| ≤ 1 := abs_average_le_one _ fun _ => joint_unit _ _ _ hf
  have hx' : x ^ (2^n : ℕ) ≤ 1 :=
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx)
  change x ^ (2^(n+n) : ℕ) ≤ joint D D f + ((2:ℝ)^n+1)*ε
  rw [pow_add,pow_mul]
  apply (dyadic_loss h₃ hx' hy hε h₁).trans
  linarith

omit [Nonempty S] [Nonempty U] [Nonempty I] in
/-- Restore one distinguished side, even when the two sample spaces have
different lengths. -/
theorem Transfers.distinguished {C : I → J → S → G} {D : K → U → G}
    (h : Transfers C D n ε) (A : V → G) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (average (fun i => boxPower (uniformWeight V) A (C i) f)) ^ (2^n : ℕ) ≤
      boxPower (uniformWeight V) A D f + ε := by
  simp_rw [freeze]
  rw [average_comm,← average_const (X := V × V) ε,← average_add]
  apply (dyadic_jensen _ _).trans
  exact average_mono fun t => h _ (delta_bound f hf _)

variable {M T R : ℕ}

/-- Combine the current loss with those from the two recursive calls. -/
def nextLoss (T M R n : ℕ) (ε : ℝ) :=
  ((2:ℝ)^n + 1)*ε + (2:ℝ)^(n+n)*stepLoss T M R

theorem Transfers.cons_of [NeZero T] [NeZero M] [NeZero R]
    {C : Fin T → J → Fin M → G} {D : K → Fin R → G}
    (h : Transfers C D n ε) (hε : 0 ≤ ε) (P : Fin T → Fin M → G) (Q : Fin R → G)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hs : ∀ f : G → ℝ, (∀ x, |f x| ≤ 1) →
      (average (fun t => boxPower (uniformWeight (Fin M)) (P t) (C t) f)) ^
        (2^(2 * Fintype.card J + 1) : ℕ) ≤
      average (fun t : Bool → Fin T => boxPower (uniformWeight (Fin R)) Q
        (copies (fun b => C (t b))) f) + δ) :
    Transfers (fun t => prepend (P t) (C t)) (prepend Q (copies (fun _ => D)))
      ((2 * Fintype.card J + 1) + (n+n)) (((2:ℝ)^n+1)*ε + (2:ℝ)^(n+n)*δ) := by
  intro f hf
  simp only [power_prepend]
  let X := fun t : Fin T => boxPower (uniformWeight (Fin M))
    (P t) (C t) f
  let Y := fun t : Bool → Fin T => boxPower (uniformWeight (Fin R))
    Q (copies (fun b => C (t b))) f
  have h₁ : average X ^ (2^(2 * Fintype.card J + 1) : ℕ) ≤ average Y + δ := hs f hf
  have hx : 0 ≤ average X := average_nonneg _ fun _ => boxPower_nonneg _ _ _ _
  have hx' : average X ≤ 1 := (average_mono (fun t : Fin T =>
    box_bounded (P t) (C t) f hf)).trans_eq (average_const _)
  have hy : |average Y| ≤ 1 := by
    apply abs_average_le_one
    intro t
    rw [abs_of_nonneg (boxPower_nonneg _ _ _ _)]
    exact box_bounded _ _ _ hf
  have h₂ := (h.twice hε).distinguished Q f hf
  rw [pow_add,pow_mul]
  apply (dyadic_loss (n := n+n) (Or.inr (pow_nonneg hx _))
    (pow_le_one₀ hx hx') hy hδ h₁).trans
  rw [← add_assoc]
  exact add_le_add_left h₂ _

theorem Transfers.cons [NeZero T] [NeZero M] [NeZero R]
    {C : Fin T → J → Fin M → G} {D : K → Fin R → G}
    (h : Transfers C D n ε) (hε : 0 ≤ ε) (A B : G) :
    Transfers (fun t => prepend (line M (affine A B (pick t))) (C t))
      (prepend (line R (fixed T A B)) (copies (fun _ => D)))
      ((2 * Fintype.card J + 1) + (n+n)) (nextLoss T M R n ε) := by
  exact h.cons_of hε (fun t => line M (affine A B (pick t))) (line R (fixed T A B))
    _ stepLoss_nonneg (affine_step A B C)

end Progressions.BoundedSplit
