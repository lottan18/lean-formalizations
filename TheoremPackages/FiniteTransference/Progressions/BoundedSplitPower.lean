import Progressions.BoundedSplit

/-! Forms of the bounded-input split with a common finite sample space in
all directions. This allows the output of one split to be split again. -/

open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BoundedSplit
open GCS

variable {G I J K S U : Type*} [Fintype G] [AddCommGroup G]
  [Fintype I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype S] [Fintype U]

/-- Changing the indexing of the sides preserves the box power. -/
theorem power_reindex (e : K ≃ J) (C : J → S → G) (f : G → ℝ) :
    power (fun k => C (e k)) f = power C f := by
  unfold power cubeForm
  rw [← average_equiv (e.arrowCongr (Equiv.refl (Bool → S))) (fun t => average
    (fun x => ∏ v, f (x + otherCornerShift C t v)))]
  congr 1
  funext t
  congr 1
  funext x
  apply Fintype.prod_equiv (e.arrowCongr (Equiv.refl Bool))
  intro v
  apply congrArg (fun z => f (x + z))
  unfold otherCornerShift
  apply Fintype.sum_equiv e
  intro k
  simp only [Equiv.arrowCongr_apply,Function.comp_apply,Equiv.refl_apply,Equiv.symm_apply_apply]

/-- The distinguished side has index `none`. -/
def prepend (A : S → G) (C : J → S → G) : Option J → S → G
  | none => A
  | some j => C j

def unpack (J S : Type*) : (Samples J S × (S × S)) ≃ Samples (Option J) S :=
  (Equiv.prodComm _ _).trans <|
    (Equiv.prodCongr (Equiv.boolArrowEquivProd S).symm (Equiv.refl _)).trans <|
      (Equiv.piOptionEquivProd (β := fun _ : Option J => Bool → S)).symm

omit [Fintype G] [Fintype S] [DecidableEq J] in
theorem prepend_shift (A : S → G) (C : J → S → G) (s : Samples J S)
    (t : S × S) (v : Corner J) :
    otherCornerShift (prepend A C) (unpack J S (s,t))
      ((Equiv.piOptionEquivProd (β := fun _ : Option J => Bool)).symm v) =
    vertexShift A C t.1 t.2 s v := by
  unfold otherCornerShift
  rw [Fintype.sum_option]
  rcases v with ⟨_|_,v⟩ <;> rfl

theorem power_prepend (A : S → G) (C : J → S → G) (f : G → ℝ) :
    power (prepend A C) f = boxPower (uniformWeight S) A C f := by
  cases Subsingleton.elim (Classical.decEq J) ‹DecidableEq J›
  let : DecidableEq J := Classical.decEq J
  rw [boxPower_eq_cube,power,cubeForm,← average_equiv (unpack J S),av_prod]
  congr 1
  funext s
  rw [av_prod]
  congr 1
  funext a
  congr 1
  funext b
  congr 1
  funext x
  symm
  apply Fintype.prod_equiv (Equiv.piOptionEquivProd (β := fun _ : Option J => Bool)).symm
  intro v
  rw [prepend_shift]

/-- Choose any side of a box as its distinguished side. -/
theorem power_at (j : J) (C : J → S → G) (f : G → ℝ) :
    power C f = boxPower (uniformWeight S) (C j) (fun k : { k // k ≠ j } => C k) f := by
  rw [← power_reindex (Equiv.optionSubtypeNe j),← power_prepend]
  congr 1
  funext k
  cases k <;> rfl

def productSamples (J S U : Type*) :
    Samples J S × Samples J U ≃ Samples J (S × U) :=
  (Equiv.arrowProdEquivProdArrow J (fun _ => Bool → S) (fun _ => Bool → U)).symm.trans <|
    Equiv.piCongrRight fun _ =>
      (Equiv.arrowProdEquivProdArrow Bool (fun _ => S) (fun _ => U)).symm

/-- A dummy sample may be added to every undistinguished side. -/
theorem boxPower_project [Nonempty U] {V : Type*} [Fintype V] (A : V → G)
    (C : J → S → G) (f : G → ℝ) :
    boxPower (uniformWeight V) A (fun j (t : S × U) => C j t.1) f =
      boxPower (uniformWeight V) A C f := by
  rw [power_energy,power_energy,← average_equiv (productSamples J S U),av_prod]
  congr 1
  funext s
  have he (t : Samples J U) :
      otherCornerShift (fun j (x : S × U) => C j x.1) (productSamples J S U (s,t)) =
        otherCornerShift C s := by
    funext v
    unfold otherCornerShift
    apply sum_congr rfl
    intro j _
    rfl
  simp only [he,average_const]

/-- Represent the two new blocks and any untouched sides with a single
sample type. Only the new difference direction uses both components. -/
def child (A : Bool → S → G) (E : K → S → G) : Option K → S × S → G :=
  prepend (difference A) (fun k t => E k t.1)

theorem power_child [Nonempty S] (A : Bool → S → G) (E : K → S → G) (f : G → ℝ) :
    power (child A E) f = boxPower (uniformWeight (S × S)) (difference A) E f := by
  rw [child,power_prepend,boxPower_project]

/-- A split as an inequality of powers with uniform sample spaces.
The input sample type is `S`, the output sample type is `S × S`. -/
theorem split_power [Nonempty I] [Nonempty S] (A : I → S → G) (C : I → J → S → G)
    (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (average (fun i => power (prepend (A i) (C i)) f)) ^
      (2^(2 * Fintype.card J + 1) : ℕ) ≤
    average (fun a : Bool → I =>
      power (child (fun b => A (a b)) (copies (fun b => C (a b)))) f) := by
  simp_rw [power_prepend,power_child]
  exact split A C f hf

/-- Split while keeping any independent directions. The output has
`1 + 2 * card J + card K` sides. -/
theorem split_power_frozen [Nonempty I] [Nonempty S] (A : I → S → G)
    (C : I → J → S → G) (D : K → S → G) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (average (fun i => power (prepend (A i) (Sum.elim (C i) D)) f)) ^
      (2^(2 * Fintype.card J + 1) : ℕ) ≤
    average (fun a : Bool → I =>
      power (child (fun b => A (a b)) (Sum.elim (copies (fun b => C (a b))) D)) f) := by
  simp_rw [power_prepend,power_child]
  exact split_frozen A C D f hf

/-- Split at a specified coordinate without rearranging the original box. -/
def splitAt (j : J) (C : I → J → S → G) (a : Bool → I) :
    Option (Bool × {k // k ≠ j}) → S × S → G :=
  child (fun b => C (a b) j) (copies (fun b k => C (a b) k))

theorem split_at [Nonempty I] [Nonempty S] (j : J) (C : I → J → S → G)
    (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (average (fun i => power (C i) f)) ^ (2^(2 * (Fintype.card J - 1) + 1) : ℕ) ≤
    average (fun a => power (splitAt j C a) f) := by
  have hc : Fintype.card {k // k ≠ j} = Fintype.card J - 1 := by simp
  simp_rw [power_at j,splitAt,power_child,← hc]
  exact split (fun i => C i j) (fun i (k : {k // k ≠ j}) => C i k) f hf

theorem abs_power_le_one [Nonempty S] (C : J → S → G) (f : G → ℝ)
    (hf : ∀ x, |f x| ≤ 1) : |power C f| ≤ 1 := by
  apply abs_average_le_one
  intro t
  apply abs_average_le_one
  intro x
  rw [abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => hf _

section Directions
variable {d N s M : ℕ} [NeZero N] {A : Type}

/-- A side in the notation of the existing dual tests samples the interval
`[1,M]` with multiplicity. -/
def interval (M : ℕ) (q : Fin s → Box d N) (j : Fin s) (t : Fin M) :=
  (t.val + 1) • q j

theorem interval_power [NeZero s] (q : A → Fin s → Box d N) (i : A)
    (f : Box d N → ℝ) :
    cubeNorm (Dual.shifts M q i) f ^ (2^s : ℕ) = power (interval M (q i)) f := by
  have h := norm_power (interval M (q i)) f
  rw [Fintype.card_fin] at h
  exact h

/-- First split directly from the moment appearing in `Repair.Concatenation`. -/
theorem split_interval [Fintype A] [Nonempty A] [NeZero M] [NeZero s]
    (j : Fin s) (q : A → Fin s → Box d N) (f : Box d N → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (average (fun i => cubeNorm (Dual.shifts M q i) f ^ (2^s : ℕ))) ^
      (2^(2 * (s - 1) + 1) : ℕ) ≤
    average (fun a => power (splitAt j (fun i => interval M (q i)) a) f) := by
  simp_rw [interval_power]
  simpa only [Fintype.card_fin] using split_at j (fun i => interval M (q i)) f hf

end Directions
end Progressions.BoundedSplit
