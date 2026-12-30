import Progressions.PETAverage
import Progressions.PETHeight
import Progressions.BoundedCompare

/-! Lemma 3.3. Embedding one list of sides into a larger list uses
only Jensen and positivity. No bound on the function is assumed. -/

open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Reference
open GCS BoundedSplit PET Progressions.Dual
open scoped Classical
variable {s t m n H M d k W N : ℕ} [NeZero N]

theorem sublist_power [NeZero M] (e : Fin s ↪ Fin t)
    (A : Fin t → Fin M → Box d N) (f : Box d N → ℝ) :
    power (fun j => A (e j)) f ^ (2^(t-s) : ℕ) ≤ power A f := by
  obtain ⟨u,hu⟩ := embedding_equiv e e.injective
  let L := {j // j ∉ Set.range e}
  let P := fun j => A (e j)
  let D := fun j : L => A (u (.inr j))
  have he : (fun j => A (u j)) = Sum.elim P D := by
    funext j
    cases j with
    | inl j => rw [hu]; rfl
    | inr j => rfl
  have hL : Fintype.card L = t-s := by
    unfold L
    rw [Fintype.card_subtype_compl,
      ← Fintype.card_congr (Equiv.ofInjective e e.injective),Fintype.card_fin,Fintype.card_fin]
  rw [← hL,← power_reindex u A,he,power_sum,joint_comm]
  have hp : power P f = average (fun t => average (frozen P t f)) := rfl
  change power P f ^ _ ≤ _
  rw [hp]
  apply (dyadic_jensen _ _).trans
  apply average_mono
  intro x
  rw [← power_reindex (Fintype.equivFin L).symm]
  exact power_lower _ _

def Form (M : ℕ) (q : Params m H → Fin s → Box d N) (f : Box d N → ℝ) :=
  cubeForm (allShifts M q) (fun _ => f)

lemma form_eq (q : Params m H → Fin s → Box d N) (f : Box d N → ℝ) :
    Form M q f = average (fun a => power (interval M (q a)) f) := by
  rw [Form,cubeForm,average_prod_type]
  rfl

lemma form_pad [NeZero H] [NeZero M] (q : Params m H → Fin t → Box d N)
    (f : Box d N → ℝ) (e : Fin s ↪ Fin t) :
    Form M (fun a j => q a (e j)) f ^ (2^(t-s) : ℕ) ≤ Form M q f := by
  rw [form_eq,form_eq]
  apply (dyadic_jensen _ _).trans
  exact average_mono (fun a => sublist_power e (interval M (q a)) f)

omit [NeZero N] in
lemma variable_push {Q : Slopes s d} (hq : ∀ j, Good n (Q j)) (hn : n ≤ m)
    (a : Params m H) (h : Fin H) :
    variableBox N H (m+1) Q (push a h) = variableBox N H m Q a := by
  ext j i
  unfold variableBox
  congr 1
  rw [MvPolynomial.eval_eq,MvPolynomial.eval_eq]
  apply sum_congr rfl
  intro u hu
  congr 1
  apply prod_congr rfl
  intro r hr
  have ht := (hq j i u (MvPolynomial.mem_support_iff.mp hu)).1 r (Finsupp.mem_support_iff.mp hr)
  rw [sample_push a h (ht.1.trans_le hn)]

theorem form_extend [NeZero H] {Q : Slopes s d} (hq : ∀ j, Good n (Q j)) (hn : n ≤ m)
    (f : Box d N → ℝ) :
    Form M (variableBox N H m Q) f = Form M (variableBox N H n Q) f := by
  induction hn with
  | refl => rfl
  | @step m hm ih =>
    rw [← ih,form_eq,form_eq,average_push]
    simp only [variable_push hq hm,average_const]


lemma form_of_large_box [NeZero H] [NeZero M] {Q : Slopes t d} {q : Slopes s d}
    (hs : 0 < s) (hq : ∀ j, Good n (q j)) (hn : n ≤ m)
    (e : Fin s ↪ Fin t) (he : ∀ j, Q (e j) = q j)
    {ε : ℝ} (hε : 0 < ε) (f : Box d N → ℝ)
    (hu : |Form M (variableBox N H m Q) f| ≤ min 1 ε ^ (2^t : ℕ)) :
    |Form M (variableBox N H n q) f| ≤ ε := by
  let : NeZero s := ⟨hs.ne'⟩
  have ha : 0 ≤ Form M (variableBox N H n q) f := by
    rw [form_eq]
    exact average_nonneg _ (fun _ => power_nonneg _ _)
  rw [abs_of_nonneg ha,← form_extend hq hn]
  have he' : (fun a j => variableBox N H m Q a (e j)) = variableBox N H m q := by
    funext a j i
    simp [variableBox,he]
  rw [← he']
  refine le_of_pow_le_pow_left₀ (pow_pos (by decide : 0 < (2:ℕ)) (t-s)).ne' hε.le
    ((form_pad _ f e).trans ((le_abs_self _).trans (hu.trans ?_)))
  exact (pow_le_pow_of_le_one (by positivity) (min_le_left 1 ε)
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le t s))).trans
      (pow_le_pow_left₀ (by positivity) (min_le_right 1 ε) _)

lemma Produced.extend {Q : Slopes s d} {P : Family d k}
    (h : Produced P W n Q) (hn : n ≤ m) : Produced P W m Q := by
  intro j
  rcases h j with h | ⟨ι,p,a,b,hh,hc,he⟩
  · exact Or.inl h
  exact Or.inr ⟨ι,p,a,b,hh.extend hn,hc,he⟩

variable {K : ℕ}

abbrev slots (k K : ℕ) := (k+1)*(K+1)

theorem slots_pos (k K : ℕ) : 0 < slots k K := Nat.mul_pos (by omega) (by omega)

def place (r : Fin k) (hs : s ≤ K) : Fin s ↪ Fin (slots k K) where
  toFun j := finProdFinEquiv (r.castSucc,Fin.castLE (hs.trans (Nat.le_succ K)) j)
  inj' := by
    intro a b hab
    exact Fin.ext (congrArg (fun x : Fin (k+1) × Fin (K+1) => x.2.val)
      (finProdFinEquiv.injective hab))

def pad {l : Fin k → ℕ} (K : ℕ) (q : ∀ r, Slopes (l r) d) : Slopes (slots k K) d :=
  fun j =>
    let u : Fin (k+1) × Fin (K+1) := finProdFinEquiv.symm j
    if hr : u.1.val < k then
      if hs : u.2.val < l ⟨u.1.val,hr⟩ then q ⟨u.1.val,hr⟩ ⟨u.2.val,hs⟩ else fun _ => 1
    else fun _ => 1

lemma pad_place {l : Fin k → ℕ} (q : ∀ r, Slopes (l r) d) (r : Fin k)
    (hl : l r ≤ K) (j : Fin (l r)) : pad K q (place r hl j) = q r j := by
  change pad K q (finProdFinEquiv (r.castSucc, Fin.castLE (hl.trans (Nat.le_succ K)) j)) = _
  unfold pad
  rw [Equiv.symm_apply_apply]
  simp [r.isLt,j.isLt]

theorem pad_all {l : Fin k → ℕ} {P : Family d k} (q : ∀ r, Slopes (l r) d)
    (hq : ∀ r, Produced P W m (q r)) (hn : ∀ r j i, q r j i ≠ 0) (K : ℕ) :
    Produced P W m (pad K q) ∧ (∀ j i, pad K q j i ≠ 0) := by
  constructor
  · intro j
    unfold pad
    dsimp only
    split
    · split
      · exact hq _ _
      · exact .inl rfl
    · exact .inl rfl
  intro j i
  unfold pad
  split
  · split
    · exact hn _ _ _
    · exact one_ne_zero
  · exact one_ne_zero

end Progressions.Reference
