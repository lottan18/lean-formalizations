import Early.SumProductBase
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The product-side inverse step. Place the origin at the least logarithm.
Equal slopes define the rays from the origin. Sums from a single ray
lie on it and sums from neighboring rays lie strictly between them. -/
open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Fan

variable {B : Finset ℝ} {v : ℝ → ℝ} {n : ℕ}

structure Rows (v : ℝ → ℝ) (B : Finset ℝ) (n : ℕ) where
  pos : ∀ b ∈ B, 0 < b
  add : AdditiveOn v B
  slope : ℕ → ℝ
  strict : StrictMonoOn slope (Set.Iic n)
  row : ℕ → Finset ℝ
  full : ∀ i ≤ n, (row i).Nonempty
  mem : ∀ i ≤ n, ∀ x : ℝ, x ∈ row i ↔ x ∈ B ∧ v x = slope i * x
  cover : ∀ b ∈ B, ∃ i ≤ n, b ∈ row i

theorem make (hp : ∀ b ∈ B, 0 < b) (ha : AdditiveOn v B)
    (hs : (B.image (fun b => v b / b)).card = n+1) : Nonempty (Rows v B n) := by
  let S := B.image (fun b => v b / b)
  let e := S.orderEmbOfFin hs
  let a (i : ℕ) : ℝ := if h : i ≤ n then e ⟨i,Nat.lt_succ_of_le h⟩ else 0
  let X (i : ℕ) := B.filter fun x => v x = a i * x
  refine ⟨⟨hp,ha,a,?_,X,?_,fun _ _ _ => mem_filter,?_⟩⟩
  · intro i hi j hj hij
    change i ≤ n at hi
    change j ≤ n at hj
    dsimp only [a]
    rw [dif_pos hi,dif_pos hj]
    exact e.strictMono (show (⟨i,by omega⟩ : Fin (n+1)) < ⟨j,by omega⟩ from hij)
  · intro i hi
    obtain ⟨x,hx,he⟩ := mem_image.mp (S.orderEmbOfFin_mem hs ⟨i,Nat.lt_succ_of_le hi⟩)
    refine ⟨x,mem_filter.mpr ⟨hx,?_⟩⟩
    simp only [a,dif_pos hi]
    exact (div_eq_iff (hp x hx).ne').mp he
  intro x hx
  have hx' : v x / x ∈ (S : Set ℝ) := mem_image.mpr ⟨x,hx,rfl⟩
  rw [← S.range_orderEmbOfFin hs] at hx'
  obtain ⟨i,hi⟩ := hx'
  refine ⟨i,Nat.le_of_lt_succ i.isLt,mem_filter.mpr ⟨hx,?_⟩⟩
  simp only [a,dif_pos (show i.val ≤ n from Nat.le_of_lt_succ i.isLt),Fin.eta]
  exact (div_eq_iff (hp x hx).ne').mp hi.symm

namespace Rows
variable (R : Rows v B n) {i j : ℕ} {x y : ℝ}

theorem lt (hi : i < j) (hj : j ≤ n) : R.slope i < R.slope j :=
  R.strict (hi.le.trans hj) hj hi

theorem sub (hi : i ≤ n) : R.row i ⊆ B := fun x hx => ((R.mem i hi x).mp hx).1

theorem val (hi : i ≤ n) (hx : x ∈ R.row i) : v x = R.slope i * x :=
  ((R.mem i hi x).mp hx).2

theorem positive (hi : i ≤ n) (hx : x ∈ R.row i) : 0 < x :=
  R.pos _ (R.sub hi hx)

theorem next (hi : i < n) (hx : x ∈ R.row i) (hy : y ∈ R.row (i+1)) :
    R.slope i * (x+y) < v (x+y) ∧ v (x+y) < R.slope (i+1) * (x+y) := by
  have h := R.lt (Nat.lt_succ_self i) hi
  rw [R.add x (R.sub hi.le hx) y (R.sub hi hy),R.val hi.le hx,R.val hi hy,mul_add,mul_add]
  exact ⟨by linarith [mul_lt_mul_of_pos_right h (R.positive hi hy)],
    by linarith [mul_lt_mul_of_pos_right h (R.positive hi.le hx)]⟩

end Rows
end Early.SumProduct.Fan
end
