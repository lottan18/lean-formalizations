import Progressions.Dual

/-! Common short shifts. Cyclic translation in every long coordinate is
measure preserving. The only errors occur at the endpoints of the interval. -/
open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.TerminalBoxes PrimeLattice.BoxDuals
noncomputable section
namespace Progressions.Dual.Short
open GCS

variable {d N s M R k : ℕ}

theorem independent {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] (F : I → X → ℝ) :
    (∏ j, average (F j)) = average (fun t : I → X => ∏ j, F j (t j)) := by
  simp only [average,prod_div_distrib,Fintype.prod_sum,prod_const,card_univ,Fintype.card_fun,
    Nat.cast_pow]

theorem eval_average [NeZero M] (j : Fin k) (i : Fin s) (b : Bool) (f : Fin M → ℝ) :
    average (fun t : Fin k → T s M => f (t j i b)) = average f := by
  let F := fun (a : Fin M) (t : Fin k → T s M) => f (a + t j i b)
  have h (a : Fin M) : average (F a) = average (fun t : Fin k → T s M => f (t j i b)) :=
    average_add_left (fun _ _ _ => a : Fin k → T s M) (fun t => f (t j i b))
  have h' (t : Fin k → T s M) : average (fun a => F a t) = average f :=
    average_equiv (Equiv.addRight (t j i b)) f
  simpa only [h,h',average_const] using average_comm F

def edge (R : ℕ) (a : Fin M) : ℝ := if M ≤ a.val + R then 1 else 0

theorem edge_average (R M : ℕ) :
    average (edge (M:=M) R) ≤ (R:ℝ)/M := by
  let S := univ.filter fun a : Fin M => M ≤ a.val + R
  have hb : S.card ≤ R := by
    rw [← card_range R]
    apply card_le_card_of_injOn (fun a : Fin M => M-1-a.val)
    · intro a ha
      have := (mem_filter.mp ha).2
      exact mem_range.mpr (by dsimp only; omega)
    · intro a _ b _ he
      apply Fin.ext
      dsimp only at he
      omega
  unfold average edge
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Fintype.card_fin]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)

abbrev Index (s k : ℕ) := Fin k × Fin s × Bool

def loss (R : ℕ) (t : Fin k → T s M) :=
  ∑ u : Index s k, 2 * edge R (t u.1 u.2.1 u.2.2)

theorem loss_average [NeZero M] (s k R : ℕ) :
    average (loss (k:=k) (s:=s) (M:=M) R) ≤ 4*s*k*(R:ℝ)/M := by
  unfold loss
  rw [average_finset_sum univ (fun u : Index s k =>
    fun t : Fin k → T s M => 2 * edge R (t u.1 u.2.1 u.2.2))]
  refine le_trans (sum_le_sum (g:=fun _ => 2*((R:ℝ)/M)) ?_) ?_
  · intro u _
    rw [average_const_mul,eval_average _ _ _ (edge R)]
    exact mul_le_mul_of_nonneg_left (edge_average R M) (by norm_num)
  simp only [sum_const,card_univ,Index,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

def safe (R : ℕ) (t : Fin k → T s M) : Prop := ∀ j i b, (t j i b).val + R < M

theorem loss_bound (R : ℕ) (t : Fin k → T s M) (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (he : safe R t → a = b) : |a-b| ≤ loss R t := by
  have hp (u : Index s k) (_ : u ∈ univ) : 0 ≤ 2 * edge R (t u.1 u.2.1 u.2.2) := by
    unfold edge
    split <;> norm_num
  by_cases h : safe R t
  · rw [he h,sub_self,abs_zero]
    exact sum_nonneg hp
  unfold safe at h
  push Not at h
  obtain ⟨j,i,b',h⟩ := h
  have hh := single_le_sum hp (mem_univ (j,i,b'))
  simp only [edge,if_pos h,mul_one] at hh
  exact (abs_sub a b).trans ((add_le_add ha hb).trans (by norm_num; exact hh))

def push (h : R ≤ M) (z : T s R) : Fin k → T s M :=
  fun _ i b => Fin.castLE h (z i b)

def delta (q : Fin s → Box d N) (t : T s M) (v : V s) :=
  offset q (val t v) - offset q (val t (root s))

theorem delta_add (q : Fin s → Box d N) (h : R ≤ M) (z : T s R)
    (t : Fin k → T s M) (ht : safe R t) (j : Fin k) (v : V s) :
    delta q ((push (k:=k) h z + t) j) v = delta q (z) v + delta q (t j) v := by
  have hs (w : V s) :
      offset q (val ((push (k:=k) h z + t) j) w) =
        (∑ i, (z i (w i)).val • q i) + offset q (val (t j) w) := by
    unfold offset
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hl := ht j i (w i)
    have hz := (z i (w i)).isLt
    change ((Fin.castLE h (z i (w i)) + t j i (w i)).val + 1) • q i =
      _ + ((t j i (w i)).val+1) • q i
    rw [Fin.val_add,Fin.val_castLE,Nat.mod_eq_of_lt (by omega),add_assoc,add_smul]
  have hz (w : V s) : offset q (val z w) =
      (∑ i, (z i (w i)).val • q i) + ∑ i, q i := by
    simp only [offset,GCS.val,add_smul,one_smul,sum_add_distrib]
  rw [delta,hs,hs,delta,hz,hz,delta]
  abel

end Progressions.Dual.Short
