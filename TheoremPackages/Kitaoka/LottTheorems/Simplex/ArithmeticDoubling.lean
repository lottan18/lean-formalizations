import LottTheorems.Simplex.Arithmetic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! # The factor of two in the complete cut operator, Lemma 8.4 -/

namespace LottTheorems.Simplex
open Matrix
noncomputable section

/-- Doubling a vector in the image loses at most one bit in each coordinate.
The tag is the quotient of 2x by q for the standard representative of x. -/
theorem matrixImageCard_le_two_pow_mul {s t q : ℕ} [NeZero q]
    (M : Matrix (Fin s) (Fin t) (ZMod q)) :
    matrixImageCard M ≤ 2^s * matrixImageCard (2 • M) := by
  classical
  let tag (x : ZMod q) : Fin 2 := ⟨2*x.val/q,
    (Nat.div_lt_iff_lt_mul (NeZero.pos q)).2 (Nat.mul_lt_mul_of_pos_left x.val_lt (by decide : 0 < 2))⟩
  have htag {x y : ZMod q} (h : 2*x = 2*y) (h' : tag x = tag y) : x = y := by
    have hm : 2*x.val % q = 2*y.val % q :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by push_cast; simpa using h)
    have hd : 2*x.val/q = 2*y.val/q := congrArg Fin.val h'
    have hx := Nat.mod_add_div (2*x.val) q
    have hy := Nat.mod_add_div (2*y.val) q
    rw [hm,hd] at hx
    exact ZMod.val_injective q (by omega)
  let F (y : Set.range M.mulVec) : Set.range (2 • M).mulVec × (Fin s → Fin 2) :=
    (⟨fun i => 2*y.1 i, by
        obtain ⟨x,hx⟩ := y.property
        refine ⟨x, ?_⟩
        simp [two_smul, Matrix.add_mulVec, hx, two_mul, Pi.add_def]⟩,
      fun i => tag (y.1 i))
  have hF : Function.Injective F := by
    intro y z h
    apply Subtype.ext
    funext i
    exact htag (congrFun (congrArg (fun z => z.1.val) h) i) (congrFun (congrArg Prod.snd h) i)
  calc
    _ ≤ Nat.card (Set.range (2 • M).mulVec × (Fin s → Fin 2)) :=
      Nat.card_le_card_of_injective F hF
    _ = _ := by simp [matrixImageCard, mul_comm]

end
end LottTheorems.Simplex
