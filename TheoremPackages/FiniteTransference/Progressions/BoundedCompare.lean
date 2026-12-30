import Progressions.BoundedDilate

/-! Apply the signed-dilation comparison one side at a time, then pad
the resulting list by arbitrary additional directions. -/

open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BoundedSplit
open GCS

variable {G J K S : Type*} [Fintype G] [AddCommGroup G] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype S] [Nonempty S] {n L H k C : ℕ}

omit [Nonempty S] in
theorem power_sum (A : J → S → G) (B : K → S → G) (f : G → ℝ) :
    power (Sum.elim A B) f = joint A B f := by
  unfold power joint
  unfold power cubeForm
  rw [← average_equiv (Equiv.sumArrowEquivProdArrow J K (Bool → S)).symm,av_prod,average_comm]
  congr 1
  funext t
  congr 1
  funext s
  exact congrArg average (freeze_product A B s t f)

def splitFirst (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) Sum.inr
  left_inv := by
    rintro (a|b)
    · simp [Subsingleton.elim a 0]
    · simp
  right_inv := by
    intro x
    cases x using Fin.cases <;> simp

def splitFirstPair (n : ℕ) : Fin 2 ⊕ (Fin n × Fin 2) ≃ Fin (n+1) × Fin 2 :=
  (Equiv.sumCongr (Equiv.uniqueProd _ (Fin 1)).symm (Equiv.refl _)).trans
    ((Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr (splitFirst n) (Equiv.refl _)))

def twice (A : J → S → G) (j : J × Fin 2) := A j.1

omit [Nonempty S] in
theorem joint_first (A : Fin (n+1) → S → G) (f : G → ℝ) :
    power A f = joint (single (A 0)) (fun i : Fin n => A i.succ) f := by
  rw [← power_reindex (splitFirst n),← power_sum]
  congr 1
  funext j
  cases j <;> rfl

omit [Nonempty S] in
theorem joint_pair (A : Fin (n+1) → S → G) (f : G → ℝ) :
    power (twice A) f = joint (duplicate (A 0)) (twice (fun i : Fin n => A i.succ)) f := by
  rw [← power_reindex (splitFirstPair n),← power_sum]
  congr 1
  funext j
  cases j <;> rfl

def costOfDilate (C : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => ((C:ℝ)^2)^(2^n : ℕ) * costOfDilate C n

theorem costOfDilate_pos (hc : 0 < C) (n : ℕ) : 0 < costOfDilate C n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => rw [costOfDilate]; positivity

theorem compare_one [NeZero L] [NeZero H] (hk : 0 < k) (h : (k+1)*L ≤ H)
    (hu : H ≤ C*L) (q : G) (E : J → S → G) (f : G → ℝ) :
    joint (single (line L ((k:ℤ) • q))) E f ^ 2 ≤
      (C:ℝ)^2 * joint (duplicate (line H q)) E f := by
  have hl := NeZero.pos L
  have hC : (H:ℝ)/L ≤ C := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hu)
  unfold joint
  apply (dyadic_jensen 1 _).trans
  rw [← average_const_mul]
  apply average_mono
  intro t
  apply (remove_one hk h q (frozen E t f)).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hC _)
    (power_nonneg _ _)

theorem compare_all [NeZero L] [NeZero H] (hk : 0 < k) (h : (k+1)*L ≤ H)
    (hu : H ≤ C*L) (Q : Fin n → G) (f : G → ℝ) :
    power (sides L (fun j => (k:ℤ) • Q j)) f ^ (2^n : ℕ) ≤
      costOfDilate C n * power (twice (sides H Q)) f := by
  induction n generalizing f with
  | zero =>
    simp [power,cubeForm,otherCornerShift,twice,costOfDilate,average_const]
  | succ n ih =>
    rw [joint_first,joint_pair,Nat.pow_succ',pow_mul,costOfDilate]
    apply (pow_le_pow_left₀ (sq_nonneg _) (compare_one hk h hu (Q 0) _ f) _).trans
    rw [mul_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [joint_comm,joint_comm (duplicate _)]
    unfold joint
    apply (dyadic_jensen _ _).trans
    rw [← average_const_mul]
    exact average_mono fun t => ih (fun j => Q j.succ) _

omit [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
theorem embedding_equiv (e : J → K) (he : Function.Injective e) :
    ∃ u : J ⊕ {k // k ∉ Set.range e} ≃ K, ∀ j, u (.inl j) = e j := by
  classical
  exact ⟨(Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun k => k ∈ Set.range e)),fun _ => rfl⟩

theorem power_pad [Nonempty J] (e : J → K) (he : Function.Injective e) (A : K → S → G)
    (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    power (fun j => A (e j)) f ^ (2^Fintype.card K : ℕ) ≤ power A f := by
  classical
  obtain ⟨u,hu⟩ := embedding_equiv e he
  let L := {k // k ∉ Set.range e}
  let P := fun j => A (e j)
  let D := fun l : L => A (u (.inr l))
  have heq : (fun i => A (u i)) = Sum.elim P D := by
    funext i
    cases i with
    | inl j => rw [hu]; rfl
    | inr l => rfl
  have hc : Fintype.card L ≤ Fintype.card K :=
    Fintype.card_le_of_injective (fun j : L => j.val) Subtype.val_injective
  have hb : power P f ≤ 1 := (le_abs_self _).trans (abs_power_le_one _ _ hf)
  apply (pow_le_pow_of_le_one (power_nonneg P f) hb
    (Nat.pow_le_pow_right (by decide : 0 < 2) hc)).trans
  rw [← power_reindex u A,heq,power_sum,joint_comm]
  have hp : power P f = average (fun t => average (frozen P t f)) := rfl
  rw [hp]
  apply (dyadic_jensen _ _).trans
  apply average_mono
  intro t
  rw [← power_reindex (Fintype.equivFin L).symm]
  exact power_lower _ _

/-- Every copied side has a slot among the equal repetitions of its
original side. Two slots per copy suffice. -/
def slot (n : ℕ) (s : ℕ) (p : Fin (count n s) × Fin 2) : Fin (s * (count n s * 2)) :=
  finProdFinEquiv (source n s p.1,finProdFinEquiv p)

theorem slot_injective (n s : ℕ) : Function.Injective (slot n s) := by
  intro p q h
  exact finProdFinEquiv.injective (congrArg Prod.snd (finProdFinEquiv.injective h))

def repeatList {s : ℕ} (t : ℕ) (A : Fin s → G) (j : Fin (s*t)) :=
  A (finProdFinEquiv.symm j).1

theorem compare_padded {s m : ℕ} [NeZero s] [NeZero H]
    (Q : Fin s → G) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    power (twice (sides H (fun j => Q (source m s j)))) f ^
      (2^(s*(count m s*2)) : ℕ) ≤ power (sides H (repeatList (count m s*2) Q)) f := by
  let : NeZero (count m s) := ⟨(count_pos m s).ne'⟩
  have hp := power_pad (slot m s) (slot_injective m s)
    (sides H (repeatList (count m s*2) Q)) f hf
  simp only [sides,repeatList,slot,Equiv.symm_apply_apply,Fintype.card_fin] at hp
  exact hp

end Progressions.BoundedSplit
