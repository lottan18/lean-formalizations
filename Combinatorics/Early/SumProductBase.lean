import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Range

namespace Early.SumProduct
open Finset
open scoped Pointwise

def gp (x r : ℚ) (n : ℕ) : Finset ℚ := (range n).image (fun i => x*r^i)
def castA (A : Finset ℕ) := A.image (fun a : ℕ => (a:ℚ))

def OneGP (A : Finset ℕ) : Prop :=
  ∃ x r : ℚ, 0 < x ∧ 1 < r ∧ ∃ n : ℕ, castA A ⊆ gp x r n

def TwoGP (A : Finset ℕ) : Prop :=
  ∃ x y r : ℚ, 0 < x ∧ 0 < y ∧ 1 < r ∧ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
    Disjoint (gp x r m) (gp y r n) ∧ castA A = gp x r m ∪ gp y r n

noncomputable section
def seg (x d : ℝ) (n : ℕ) : Finset ℝ := (range n).image (fun i : ℕ => x+(i:ℝ)*d)

def TwoAP (B : Finset ℝ) : Prop :=
  ∃ x y d : ℝ, 0 < d ∧ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
    Disjoint (seg x d m) (seg y d n) ∧ B = seg x d m ∪ seg y d n

def AdditiveOn (v : ℝ → ℝ) (B : Finset ℝ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, v (x+y) = v x + v y

end
end Early.SumProduct
