import LottTheorems.Simplex.Arithmetic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! # Changing the prime-power level in Lemma 8.4

Multiplying the entries by p embeds matrices modulo n into matrices modulo
np. Reduction of the argument modulo n intertwines their actions, so the
two image cardinalities agree. -/

namespace LottTheorems.Simplex
open Matrix Finset
noncomputable section

private def liftedResidue (p n : ℕ) (x : ZMod n) : ZMod (n*p) := ↑(x.val*p)

private lemma liftedResidue_nat (p n a : ℕ) :
    liftedResidue p n (a : ZMod n) = ((a*p : ℕ) : ZMod (n*p)) := by
  unfold liftedResidue
  rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq a n).mul_right' p

/-- Multiplication by p, from modulus n into modulus np. -/
def scaleResidue (p n : ℕ) [NeZero n] : ZMod n →+ ZMod (n*p) where
  toFun := liftedResidue p n
  map_zero' := by simp [liftedResidue]
  map_add' x y := by
    obtain ⟨a,rfl⟩ : ∃ a : ℕ, (a : ZMod n) = x := ⟨_, ZMod.natCast_zmod_val x⟩
    obtain ⟨b,rfl⟩ : ∃ b : ℕ, (b : ZMod n) = y := ⟨_, ZMod.natCast_zmod_val y⟩
    rw [← Nat.cast_add, liftedResidue_nat, liftedResidue_nat, liftedResidue_nat, add_mul, Nat.cast_add]

@[simp] theorem scaleResidue_nat (p n : ℕ) [NeZero n] (a : ℕ) :
    scaleResidue p n (a : ZMod n) = ((a*p : ℕ) : ZMod (n*p)) := liftedResidue_nat p n a

theorem scaleResidue_injective (p n : ℕ) [NeZero p] [NeZero n] :
    Function.Injective (scaleResidue p n) := by
  intro x y h
  change ((x.val*p : ℕ) : ZMod (n*p)) = ((y.val*p : ℕ) : ZMod (n*p)) at h
  have h' := ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).mul_right_cancel' (NeZero.ne p)
  simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h'

private theorem scaleResidue_mul (p n : ℕ) [NeZero p] [NeZero n] (x : ZMod n) (y : ZMod (n*p)) :
    scaleResidue p n x * y = scaleResidue p n (x * ZMod.castHom (dvd_mul_right n p) (ZMod n) y) := by
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, (a : ZMod n) = x := ⟨_,ZMod.natCast_zmod_val x⟩
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, (b : ZMod (n*p)) = y := ⟨_,ZMod.natCast_zmod_val y⟩
  rw [map_natCast (ZMod.castHom (dvd_mul_right n p) (ZMod n)) b,
    ← Nat.cast_mul a b, scaleResidue_nat, scaleResidue_nat]
  push_cast
  ring

theorem matrixImageCard_scaleResidue {ι κ : Type*} [Fintype κ] (p n : ℕ)
    [NeZero p] [NeZero n] (M : Matrix ι κ (ZMod n)) :
    matrixImageCard (M.map (scaleResidue p n)) = matrixImageCard M := by
  let red := ZMod.castHom (dvd_mul_right n p) (ZMod n)
  let e (y : ι → ZMod n) := fun i => scaleResidue p n (y i)
  have he : Function.Injective e := fun _ _ h => funext fun i =>
    scaleResidue_injective p n (congrFun h i)
  have hact (x : κ → ZMod (n*p)) :
      (M.map (scaleResidue p n)).mulVec x = e (M.mulVec (red ∘ x)) := by
    funext i
    simp only [e, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, scaleResidue_mul,
      red, Function.comp_apply]
  let f (y : Set.range M.mulVec) : Set.range (M.map (scaleResidue p n)).mulVec :=
    ⟨e y.val, by
      obtain ⟨x,hx⟩ := y.property
      refine ⟨fun j => (x j).val, ?_⟩
      rw [hact, ← hx]
      congr 2
      funext j
      simp [red]⟩
  apply Nat.card_congr (Equiv.ofBijective f ?_).symm
  constructor
  · exact fun _ _ h => Subtype.ext (he (congrArg Subtype.val h))
  · rintro ⟨y, x, rfl⟩
    exact ⟨⟨_,Set.mem_range_self (red ∘ x)⟩, Subtype.ext (hact x).symm⟩

/-- The divisible entries in the prime-power recursion are exactly the
nonunits, including the first step from modulus p to modulus 1. -/
theorem mem_range_scaleResidue_iff_nonunit (p m : ℕ) [Fact p.Prime]
    (x : ZMod (p^m*p)) :
    x ∈ Set.range (scaleResidue p (p^m)) ↔ ¬ IsUnit x := by
  have hp : Nat.Prime p := Fact.out
  have hg (a : ℕ) : a.Coprime (p^m*p) ↔ ¬ p ∣ a := by
    rw [← pow_succ, Nat.coprime_pow_right_iff (Nat.succ_pos _), Nat.coprime_comm, hp.coprime_iff_not_dvd]
  have hu : IsUnit x ↔ ¬ p ∣ x.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    exact hg x.val
  rw [hu, not_not]
  constructor
  · rintro ⟨y,rfl⟩
    change p ∣ ((↑(y.val*p) : ZMod (p^m*p))).val
    rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right y.val_lt hp.pos)]
    exact dvd_mul_left _ _
  · rintro ⟨a,ha⟩
    refine ⟨(a : ZMod (p^m)), ?_⟩
    rw [scaleResidue_nat, mul_comm a p, ← ha, ZMod.natCast_zmod_val]

end
end LottTheorems.Simplex
