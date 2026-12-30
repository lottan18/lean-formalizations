import Early.SumFanCount
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Extremality forces each ray to have minimal doubling and
each interior ray to be a singleton. -/
open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Fan

private theorem chain_bound {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℕ)
    (hp : ∀ i ≤ n, 0 < f i) :
    (∑ i ∈ range (n+1), f i) ≤ (∑ i ∈ range n, f i * f (i+1)) + 1 ∧
    ((∑ i ∈ range n, f i * f (i+1)) + 1 ≤ (∑ i ∈ range (n+1), f i) →
      (∀ i, 0 < i → i < n → f i = 1) ∧ (n = 1 → f 0 = 1 ∨ f n = 1)) := by
  cases n with
  | zero => omega
  | succ t =>
    have hl (i : ℕ) (hi : i ∈ range t) : f i ≤ f i * f (i+1) := by
      have h := mem_range.mp hi
      exact Nat.le_mul_of_pos_right _ (hp _ (by omega))
    have ha := sum_le_sum hl
    have hb := hp t (by omega)
    have hc := hp (t+1) le_rfl
    have hd : f t + f (t+1) ≤ f t * f (t+1) + 1 := by
      nlinarith [Nat.mul_le_mul (show 1 ≤ f t from hb) (show 1 ≤ f (t+1) from hc)]
    rw [sum_range_succ, sum_range_succ f t, sum_range_succ]
    constructor
    · omega
    intro h
    have hs : ∑ i ∈ range t, f i = ∑ i ∈ range t, f i * f (i+1) := by omega
    constructor
    · rintro (_|i) hi hu
      · omega
      have hle := (sum_eq_sum_iff_of_le hl).mp hs i (mem_range.mpr (by omega))
      have hh := hp i (by omega)
      nlinarith [hp (i+1) (by omega)]
    intro ht
    have : t = 0 := by omega
    subst t
    by_contra! he
    obtain ⟨h₁,h₂⟩ := he
    simp only [Nat.zero_add] at *
    have ht : f 0 + f 1 = f 0 * f 1 + 1 := by omega
    have h₁' : 2 ≤ f 0 := by omega
    have h₂' : 2 ≤ f 1 := by omega
    nlinarith

namespace Rows
variable {B : Finset ℝ} {v : ℝ → ℝ} {n : ℕ} (R : Rows v B n)
variable {i j : ℕ} {x y : ℝ}

theorem cardinalities (hn : 1 ≤ n) :
    2 * B.card ≤ R.axes.card ∧ B.card ≤ R.gaps.card + 1 := by
  rw [R.card_rows,R.card_axes,R.card_gaps,mul_sum]
  refine ⟨sum_le_sum (fun i hi => R.card_axis (Nat.le_of_lt_succ (mem_range.mp hi))),?_⟩
  exact (chain_bound hn (fun i => (R.row i).card) (fun i hi =>
    card_pos.mpr (R.full i hi))).1

include R in
theorem lower (hn : 1 ≤ n) : 3 * B.card ≤ (insert 0 B + insert 0 B).card := by
  apply le_trans _ (card_le_card R.contained)
  rw [R.card_fan]
  obtain ⟨h₁,h₂⟩ := R.cardinalities hn
  omega

def tight (B : Finset ℝ) : Prop := (insert 0 B + insert 0 B).card ≤ 3 * B.card

theorem sat (hn : 1 ≤ n) (hs : tight B) :
    R.fan = insert 0 B + insert 0 B ∧ R.axes.card = 2 * B.card ∧
      R.gaps.card + 1 = B.card := by
  unfold tight at hs
  obtain ⟨h₁,h₂⟩ := R.cardinalities hn
  have h₃ := card_le_card R.contained
  have h₄ := R.card_fan
  exact ⟨eq_of_subset_of_card_le R.contained (by omega),by omega,by omega⟩

theorem single (hn : 1 ≤ n) (hs : tight B) :
    (∀ i, 0 < i → i < n → (R.row i).card = 1) ∧
      (n = 1 → (R.row 0).card = 1 ∨ (R.row n).card = 1) := by
  apply (chain_bound hn (fun i => (R.row i).card)
    (fun i hi => card_pos.mpr (R.full i hi))).2
  rw [← R.card_rows,← R.card_gaps,(R.sat hn hs).2.2]

theorem closed (hn : 1 ≤ n) (hs : tight B) (hi : i ≤ n) : R.edge i = R.axis i := by
  have he := (R.sat hn hs).2.1
  rw [R.card_rows,R.card_axes,mul_sum] at he
  have hh := (sum_eq_sum_iff_of_le (s := range (n+1))
    (fun j hj => R.card_axis (Nat.le_of_lt_succ (mem_range.mp hj)))).mp he.symm
    i (mem_range.mpr (by omega))
  apply eq_of_subset_of_card_le (R.edge_subset hi)
  rw [R.card_edge hi,hh]

end Rows
end Early.SumProduct.Fan
end
