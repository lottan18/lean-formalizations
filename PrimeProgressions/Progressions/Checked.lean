import Progressions.Separated
open Finset Polynomial
noncomputable section
namespace Progressions.PET
variable {ι : Type} {d n l k W : ℕ} {i : Fin d} {p : ι → Y d} {r : ι} {s : Finset ι}

theorem initial_separated (P : Family d k) (hp : Vanishes P) (hg : generalPosition P)
    (hi : Function.Injective P) (hw : 0 < W) (i : Fin d) (r : Fin k) :
    Separated (initial P W) i r := by
  intro x y _ _ hz
  apply hi
  funext j
  apply sub_eq_zero.mp
  have he : ((initial P W x - initial P W y) j).natDegree = 0 :=
    ((start P hg hw x y).common j i).trans hz
  ext a
  cases a with
  | zero => simp [coeff_zero_eq_eval_zero,hp x j,hp y j]
  | succ a =>
    have hc := coeff_eq_zero_of_natDegree_lt
      (show ((initial P W x - initial P W y) j).natDegree < a+1 by omega)
    rw [initial_coeff] at hc
    have hh := MvPolynomial.C_injective ℕ ℤ (hc.trans (map_zero _).symm)
    rw [coeff_zero]
    exact (mul_eq_zero.mp hh).resolve_right (by positivity)

/-- In a terminal system distinct indices give distinct slopes even
after projecting to any one of the d coordinates. -/
def DistinctSlopes (s : Finset ι) (p : ι → Y d) (r : ι) :=
  ∀ j : Fin d, Set.InjOn (fun x => (projected p j r x).coeff 1) s

theorem distinct_slopes (hp : System n p) (h : Separated p i r)
    (hl : ∀ x ∈ s, ∀ j, (projected p j r x).natDegree ≤ 1) :
    DistinctSlopes s p r := by
  intro j x hx y hy he
  apply h
  · rw [projected,reverse_deg];exact hl x hx i
  · rw [projected,reverse_deg];exact hl y hy i
  rw [projected,(hp x y).common i j,← sub_sub_sub_cancel_right (p x) (p y) (p r),Pi.sub_apply]
  apply Nat.eq_zero_of_le_zero
  apply dropDegree ((natDegree_sub_le _ _).trans (max_le (hl x hx j) (hl y hy j)))
  rw [coeff_sub]
  exact sub_eq_zero.mpr he

/-- A certificate retains the separation and the pivot data along the
specific path. Each side of the terminal box has all coordinates nonzero. -/
inductive Checked (i : Fin d) : ℕ → {ι : Type} → Finset ι → (ι → Y d) → ι → ℕ → Prop
  | finish {n : ℕ} {ι : Type} {s : Finset ι} {p : ι → Y d} {r : ι} :
    r ∈ s → System n p → Separated p i r → DistinctSlopes s p r →
    (∀ x ∈ s, ∀ j, (projected p j r x).natDegree ≤ 1) →
    (∀ x ∈ s, x ≠ r → ∀ j, (projected p j r x).coeff 1 ≠ 0) →
    (∀ x ∈ s, Good n (fun j => (projected p j r x).coeff 1)) →
    Checked i n s p r 0
  | step {n l : ℕ} {ι : Type} {s : Finset ι} {p : ι → Y d} {r : ι} (a : ι) :

    r ∈ s → a ∈ s → 1 < (projected p i a r).natDegree →
    System n p → Separated p i r →
    Checked i (n+2) (live s (projected p i a)) (double n p a id) (r,false) l →
    Checked i n s p r (l+1)

theorem Schedule.checked (hs : Schedule i n s p r l) (h : Separated p i r) : Checked i n s p r l := by
  induction hs with
  | @finish n ι s p r hr hp hl =>
    have ht := distinct_slopes hp h hl
    refine .finish hr hp h ht hl ?_ (fun x hx => hp.terminal x r (hl x hx))
    intro x hx hne j hz
    exact hne (ht j hx hr (hz.trans (by simp [projected])))
  | step a hr ha hn hp _ ih => exact .step a hr ha hn hp h (ih (h.step hp hn))

theorem lemma_3_2_and_descent {D : ℕ} (i : Fin d) (P : Family d k) (hz : Vanishes P)
    (hg : generalPosition P) (hi : Function.Injective P) (r : Fin k)
    (hw : 0 < W) (hp : ∀ b, (P r i - P b i).natDegree ≤ D) :
    ∃ l ≤ uniformBound D k (fun x => 2*x), Checked i 0 univ (initial P W) r l := by
  obtain ⟨l,hl,hh⟩ := schedule_of_family i P hg r hw hp
  exact ⟨l,hl,hh.checked (initial_separated P hz hg hi hw i r)⟩

end Progressions.PET
