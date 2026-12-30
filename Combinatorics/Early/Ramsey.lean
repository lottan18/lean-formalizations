import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
open Finset
namespace Early.Ramsey
variable {r : ℕ}

def Forces (t : Fin r → ℕ) (n : ℕ) : Prop :=
  ∀ (s : Finset ℕ), n ≤ s.card → ∀ c : ℕ → ℕ → Fin r,
    ∃ (i : Fin r) (a : Finset ℕ), a ⊆ s ∧ a.card = t i ∧
      ∀ x ∈ a, ∀ y ∈ a, x < y → c x y = i

def lower (t : Fin r → ℕ) (i j : Fin r) := if j = i then t j - 1 else t j

theorem pigeonhole (s : Finset ℕ) (f : ℕ → Fin r) (n : Fin r → ℕ)
    (h : ∑ i, (n i - 1) < s.card) :
    ∃ i, n i ≤ (s.filter fun a => f a = i).card := by
  by_contra! h'
  apply h.not_ge
  have he : s.card = ∑ i : Fin r, (s.filter fun a => f a = i).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [he]
  exact sum_le_sum fun i _ => Nat.le_sub_one_of_lt (h' i)

/-- Proposition 2.2, in the form avoiding subtraction across a sum. -/
theorem recursion {t n : Fin r → ℕ} (ht : ∀ i, 0 < t i)
    (h : ∀ i, Forces (lower t i) (n i)) :
    Forces t ((∑ i, (n i - 1)) + 2) := by
  intro s hs c
  have he : s.Nonempty := card_pos.mp (by omega)
  let x := s.min' he
  have hx : x ∈ s := min'_mem _ he
  obtain ⟨i,hi⟩ := pigeonhole (s.erase x) (c x) n (by rw [card_erase_of_mem hx];omega)
  obtain ⟨j,a,ha,hc,hm⟩ := h i _ hi c
  have hg (z) (hz : z ∈ a) : z ≠ x ∧ z ∈ s := mem_erase.mp (mem_filter.mp (ha hz)).1
  have ha' : a ⊆ s := fun z hz => (hg z hz).2
  by_cases hij : j = i
  · subst j
    refine ⟨i,insert x a,insert_subset hx ha',?_,?_⟩
    · rw [card_insert_of_notMem (fun hh => (hg _ hh).1 rfl),hc,lower,if_pos rfl]
      exact Nat.sub_add_cancel (ht i)
    intro y hy z hz hyz
    rcases mem_insert.mp hz with rfl|hz
    · rcases mem_insert.mp hy with rfl|hy
      · exact (lt_irrefl _ hyz).elim
      · exact (hyz.not_ge (min'_le _ _ (hg y hy).2)).elim
    rcases mem_insert.mp hy with rfl|hy
    · exact (mem_filter.mp (ha hz)).2
    exact hm _ hy _ hz hyz
  exact ⟨j,a,ha',by simpa [lower,hij] using hc,hm⟩

theorem exists_forcing (t : Fin r → ℕ) (ht : ∀ i, 0 < t i) :
    ∃ n, Forces t n := by
  by_cases h : ∃ i, t i = 1
  · obtain ⟨i,hi⟩ := h
    refine ⟨1,fun s hs c => ?_⟩
    obtain ⟨x,hx⟩ := card_pos.mp hs
    refine ⟨i,{x},singleton_subset_iff.mpr hx,by simp [hi],?_⟩
    simp
  push Not at h
  have ih (i : Fin r) : ∃ n, Forces (lower t i) n := by
    apply exists_forcing
    intro j
    have := ht j
    have := h j
    unfold lower
    split <;> omega
  choose n hn using ih
  exact ⟨_,recursion ht hn⟩
termination_by ∑ i, t i
decreasing_by
  apply sum_lt_sum
  · intro j _
    unfold lower
    split <;> omega
  · exact ⟨i,mem_univ _,by simp [lower,Nat.sub_lt (ht i) Nat.one_pos]⟩

open Classical in
noncomputable def number (r k : ℕ) (hk : 0 < k) :=
  Nat.find (exists_forcing (r:=r) (fun _ => k) (fun _ => hk))

theorem spec {k : ℕ} (hk : 0 < k) :
    Forces (r:=r) (fun _ => k) (number r k hk) := by
  classical
  exact Nat.find_spec (exists_forcing _ (fun _ => hk))

end Early.Ramsey
