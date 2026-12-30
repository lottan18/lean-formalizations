import Early.SumFanLocal
import Early.SumFanTriple
import Early.SumFanSegment
import Early.SumFanChain
import Early.SumProductProjection

/-! # The product-side Freiman alternatives

For Corollaries 2.2 and 3.2 we need only the containment in a geometric
progression, without a bound on its length, or the two-progression conclusion.
A prime valuation supplies the second coordinate. The equality case in
the planar count is analyzed by the ordered rays from the left endpoint. -/
open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Fan
namespace Rows
variable {B : Finset ℝ} {v : ℝ → ℝ} {n : ℕ} (R : Rows v B n)
variable {i j : ℕ} {x y : ℝ}

include R in
theorem two (hn : 1 ≤ n) (hs : tight B) (hb : 6 ≤ B.card) : TwoAP (insert 0 B) := by
  have hm := R.single hn hs
  have hc := R.locality hs
  apply chain_twoAP R.low (fun i => (R.row i).card) hn
  · exact fun i hi => R.positive hi (R.low_mem hi)
  · exact fun i hi => card_pos.mpr (R.full i hi)
  · intro i hi j hj hij he
    exact disjoint_left.mp (R.row_disjoint hi hj hij) (R.low_mem hi) (he.symm ▸ R.low_mem hj)
  · intro x
    constructor
    · intro hx
      obtain ⟨i,hi,hx⟩ := R.cover _ hx
      refine ⟨i,hi,?_⟩
      rw [← R.segment hn hs hi]
      exact hx
    · rintro ⟨i,hi,hx⟩
      rw [← R.segment hn hs hi] at hx
      exact R.sub hi hx
  · exact hm.1
  · intro ht
    rcases show n = 1 ∨ n = 2 by omega with h|h
    · exact hm.2 h
    subst n
    apply R.ends_two hc hm.1 rfl
    rw [R.card_rows] at hb
    simpa [sum_range_succ] using hb
  · exact R.triple hc hm.1
  intro i hi j hj hij
  rw [← R.segment hn hs hi,← R.segment hn hs hj]
  exact R.row_disjoint hi hj hij

end Rows
end Early.SumProduct.Fan

namespace Early.SumProduct
variable {A : Finset ℕ}

theorem inverse_small (hp : ∀ a ∈ A, 0 < a) (hk : 3 ≤ A.card)
    (h : (A*A).card ≤ 3*A.card-4) : OneGP A := by
  by_contra hh
  obtain ⟨B,v,hp',hk',hcard,ha,hd,_⟩ := projection hp hk hh
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (show
    (B.image (fun b => v b / b)).card ≠ 0 by omega)
  obtain ⟨R⟩ := Fan.make hp' ha he
  have := R.lower (by omega)
  omega

theorem inverse_three (hp : ∀ a ∈ A, 0 < a) (hk : 7 ≤ A.card)
    (h : (A*A).card ≤ 3*A.card-3) : OneGP A ∨ TwoGP A := by
  by_cases hh : OneGP A
  · exact Or.inl hh
  obtain ⟨B,v,hp',hk',hcard,ha,hd,ht⟩ := projection hp (by omega) hh
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (show
    (B.image (fun b => v b / b)).card ≠ 0 by omega)
  obtain ⟨R⟩ := Fan.make hp' ha he
  exact Or.inr (ht (R.two (by omega) (by unfold Fan.Rows.tight; omega) (by omega)))

end Early.SumProduct
end
