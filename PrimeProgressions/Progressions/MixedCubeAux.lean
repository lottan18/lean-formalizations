import Progressions.FormsInput

/-! The two sides of a product of tests may have different dimensions
and different step ranges. Pair samples in both ranges at every
coordinate and integrate out the unused coordinates. -/
open Finset PrimeLattice.IndependentBases PrimeLattice.BoxDuals
open PrimeLattice.CoherentDensification PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Dual
open GCS Forms Model
variable {s r M R d N : ℕ} [NeZero N] {A : Type}

/-- Mixed box shift with the first block averaged in A. -/
def mixedShift (M R : ℕ) (q : A → Fin s → Box d N) (b : Fin r → Box d N)
    (t : A × T s M × T r R) (u : V s × V r) :=
  shifts M q t.1 t.2.1 u.1 + offset b (val t.2.2 u.2)

def mixedSlack (s r : ℕ) (η : ℝ) := (η/2)^Fintype.card (V s × V r)

def mixedSlice (M R : ℕ) (q : A → Fin s → Box d N) (b : Fin r → Box d N)
    (a : A) (t : T s M × T r R) := mixedShift M R q b (a,t)

/-- Left directions use the first component and right directions use the
second component. The remaining samples are independent dummy variables. -/
def mixedSamples (s r M R : ℕ) :
    Samples (Fin s ⊕ Fin r) (Fin M × Fin R) ≃ (T s M × T r R) × (T s R × T r M) where
  toFun t := (((fun i c => (t (.inl i) c).1), (fun j c => (t (.inr j) c).2)),
    ((fun i c => (t (.inl i) c).2), (fun j c => (t (.inr j) c).1)))
  invFun t := Sum.elim (fun i c => (t.1.1 i c,t.2.1 i c))
    (fun j c => (t.2.2 j c,t.1.2 j c))
  left_inv t := by funext i c; cases i <;> rfl
  right_inv _ := rfl

def mixedOffset (M R : ℕ) (q : A → Fin s → Box d N) (b : Fin r → Box d N) (a : A)
    (t : Fin s ⊕ Fin r → Fin M × Fin R) :=
  offset (q a) (fun i => (t (.inl i)).1) + offset b (fun i => (t (.inr i)).2)

variable [NeZero M] [NeZero R]

theorem mixed_transport (q : A → Fin s → Box d N) (b : Fin r → Box d N)
    (a : A) (F : V s × V r → Box d N → ℝ) :
    cubeForm (mixedSlice M R q b a) F =
      cube (mixedOffset M R q b a)
        (fun v => F (Equiv.sumArrowEquivProdArrow (Fin s) (Fin r) Bool v)) := by
  let D := mixedOffset M R q b a
  let e := Equiv.sumArrowEquivProdArrow (Fin s) (Fin r) Bool
  let S := fun t : (T s M × T r R) × (T s R × T r M) => mixedSlice M R q b a t.1
  rw [← GCS.transport D e (mixedSamples s r M R) S (fun _ _ => rfl)]
  unfold cubeForm
  rw [average_prod_type (fun t : (T s M × T r R) × (T s R × T r M) =>
    average (fun x => ∏ v, F v (x + S t v)))]
  simp only [S,average_const]

theorem mixed_gcs (q : A → Fin s → Box d N) (b : Fin r → Box d N)
    (a : A) (F : V s × V r → Box d N → ℝ) :
    |cubeForm (mixedSlice M R q b a) F| ≤
      ∏ u, cubeNorm (mixedSlice M R q b a) (F u) := by
  let e := Equiv.sumArrowEquivProdArrow (Fin s) (Fin r) Bool
  apply le_of_pow_le_pow_left₀ (Fintype.card_ne_zero (α:=V s × V r))
    (prod_nonneg (fun _ _ => cubeNorm_nonneg _ _))
  rw [← prod_pow]
  simp only [cubeNorm_pow_card,mixed_transport]
  rw [← Fintype.card_congr e,← Equiv.prod_comp e
    (fun v => |cube (mixedOffset M R q b a) (fun _ => F v)|)]
  exact gcs (mixedOffset M R q b a) _

theorem mixed_diagonal [NeZero s] (q : A → Fin s → Box d N) (b : Fin r → Box d N)
    (a : A) (f : Box d N → ℝ) :
    0 ≤ cubeForm (mixedSlice M R q b a) (fun _ => f) := by
  rw [mixed_transport]
  have he := reflected (.inl 0 : Fin s ⊕ Fin r) (mixedOffset M R q b a)
    (fun _ => f) false
  exact (average_nonneg _ (fun _ => sq_nonneg _)).trans_eq he.symm

variable [Fintype A]

omit [NeZero M] [NeZero R] in
theorem mixed_slices (q : A → Fin s → Box d N) (b : Fin r → Box d N)
    (F : V s × V r → Box d N → ℝ) :
    cubeForm (mixedShift M R q b) F =
      average (fun a => cubeForm (mixedSlice M R q b a) F) := by
  unfold cubeForm
  rw [average_prod_type]
  rfl

theorem mixed_centered [NeZero s] (q : A → Fin s → Box d N) (b : Fin r → Box d N)
    {nu : Box d N → ℝ} {η : ℝ}
    (hu : Uniform (mixedShift M R q b) nu η) :
    average (fun a => cubeNorm (mixedSlice M R q b a) (fun x => nu x - 1) ^
      Fintype.card (V s × V r)) ≤ 2^Fintype.card (V s × V r) * η := by
  have h := centered hu
  rw [mixed_slices] at h
  simp only [cubeNorm_pow_card,abs_of_nonneg (mixed_diagonal q b _ _)]
  exact le_trans (le_abs_self _) h

end Progressions.Dual
