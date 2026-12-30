import GroupIntersective.RicePrimitive

/-! # Residue classes

We work at a fixed modulus q even when restricting to x + pℤ.
This accounts exactly for the repeated representatives. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace GroupIntersective.Rice
variable {p q : ℕ}

def period (q : ℕ) (F : ℤ → ℂ) : Prop :=
  ∀ ⦃x y : ℤ⦄, x ≡ y [ZMOD (q:ℤ)] → F x = F y

def total (q : ℕ) [NeZero q] (F : ℤ → ℂ) : ℂ := ∑ x : ZMod q, F x.val

theorem total_translate [NeZero q] {F : ℤ → ℂ} (hf : period q F) (z : ℤ) :
    total q (fun x => F (x + z)) = total q F := by
  apply Fintype.sum_equiv (Equiv.addRight (z:ZMod q))
  intro x
  apply hf
  rw [← ZMod.intCast_eq_intCast_iff]
  simp

theorem total_reduce [NeZero p] [NeZero q] (hd : p ∣ q)
    {F : ℤ → ℂ} (hf : period p F) :
    (p:ℂ) * total q F = (q:ℂ) * total p F := by
  have hq : period q F := fun _ _ h => hf (h.of_dvd (Int.natCast_dvd_natCast.mpr hd))
  calc
    _ = ∑ x : ZMod p, total q (fun y => F (y + x.val)) := by
      simp only [total_translate hq,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    _ = ∑ y : ZMod q, total p (fun x => F (x + y.val)) := by
      rw [show (∑ x : ZMod p, total q (fun y => F (y + x.val))) =
        ∑ x : ZMod p, ∑ y : ZMod q, F (y.val + (x.val:ℤ)) from rfl,sum_comm]
      simp only [total,add_comm]
    _ = _ := by simp only [total_translate hf,sum_const,card_univ,ZMod.card,nsmul_eq_mul]

theorem total_partition [NeZero p] [NeZero q] (hd : p ∣ q)
    {F : ℤ → ℂ} (hf : period q F) :
    (p:ℂ) * total q F = ∑ x : ZMod p, total q (fun y => F (x.val + (p:ℤ)*y)) := by
  let G := fun x : ℤ => total q (fun y => F (x + (p:ℤ)*y))
  have hG : period p G := by
    intro x y h
    obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h
    have hs : period q (fun a => F (x + (p:ℤ)*a)) :=
      fun _ _ ha => hf ((ha.mul_left _).add_left _)
    change total q (fun a => F (x + (p:ℤ)*a)) = _
    rw [← total_translate hs z]
    unfold G
    congr 1
    funext a
    congr 1
    rw [mul_add,add_comm _ ((p:ℤ)*z),← add_assoc,← hz,add_sub_cancel]
  have ht : total q G = (q:ℂ) * total q F := by
    change (∑ x : ZMod q, ∑ y : ZMod q, F (x.val + (p:ℤ)*y.val)) = _
    rw [sum_comm]
    change (∑ y : ZMod q, total q (fun x => F (x + (p:ℤ)*y.val))) = _
    simp only [total_translate hf,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne q : (q:ℂ) ≠ 0)
  rw [mul_left_comm,← ht]
  exact total_reduce hd hG

def phase (f : ℤ[X]) (q : ℕ) (a : ℤ) (x : ℤ) := character q (a * f.eval x)

theorem phase_period (f : ℤ[X]) (q : ℕ) [NeZero q] (a : ℤ) : period q (phase f q a) :=
  fun _ _ h => character_congr (NeZero.pos _) ((eval_congr f h).mul_left a)

def full (f : ℤ[X]) (q : ℕ) [NeZero q] (a : ℤ) := total q (phase f q a)

theorem full_trivial (f : ℤ[X]) (q : ℕ) [NeZero q] (a : ℤ) : ‖full f q a‖ ≤ (q:ℝ) := by
  apply (norm_sum_le _ _).trans
  simp [phase,character,e_norm,ZMod.card]

theorem full_partition (f : ℤ[X]) [NeZero p] [NeZero q] (hd : p ∣ q) (a : ℤ) :
    (p:ℂ) * full f q a = ∑ x : ZMod p, full (branch f p x.val) q a := by
  rw [full,total_partition hd (phase_period _ _ _)]
  simp only [full,total,phase,branch_eval]

end GroupIntersective.Rice
