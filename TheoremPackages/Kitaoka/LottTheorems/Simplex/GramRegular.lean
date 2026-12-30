import LottTheorems.Simplex.GramChartCount

/-! Uniform lower bound for the regular part of the Gram fiber at odd primes. -/
namespace LottTheorems.Simplex.GramChart
noncomputable section
open Matrix Finset
open scoped Classical
variable {s d k p : ℕ} [Fact p.Prime]

theorem good_le_regular (E : Frame s d (ZMod p)) (hp : p ≠ 2)
    (Δ : Fin (k+1) → Point d) (n : ℕ) :
    Nat.card {X : Rows k d (ZMod p) // E.Good X} ≤
      regularGramCount Δ p n * p^((k+1).choose 2) := by
  have h2 : (2:ZMod p) ≠ 0 := by
    have hlt : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)
    have hv : ((2:ℕ):ZMod p).val = 2 := ZMod.val_natCast_of_lt hlt
    intro h
    rw [show ((2:ℕ):ZMod p) = 0 by simpa only [Nat.cast_ofNat] using h,ZMod.val_zero] at hv
    contradiction
  let Xs := {X : Rows k d (ZMod p) // E.Good X}
  let Ys := {Y // residueGramEquations Δ p n Y ∧ LocalGram.HasDual Y}
  let B (X : Xs) (i j : Fin k) : ZMod p :=
    ((n:ZMod p) * (referenceGram Δ i j : ZMod p) - X.val i ⬝ᵥ X.val j)/2
  have hs (X : Xs) (i j : Fin k) : B X i j = B X j i := by
    have hG : referenceGram Δ i j = referenceGram Δ j i :=
      dotProduct_comm (anchoredRows Δ i) (anchoredRows Δ j)
    simp only [B,hG,dotProduct_comm (X.val i) (X.val j)]
  let Y (X : Xs) : Ys := ⟨E.shift X.val (B X), by
    refine ⟨?_, E.has_dual _ (E.shift_good _ X.property _)⟩
    intro i j
    change E.shift X.val (B X) i ⬝ᵥ E.shift X.val (B X) j = _
    rw [E.shift_dot _ X.property,hs X j i]
    dsimp only [B]
    field_simp
    <;> ring⟩
  let f : Xs → Ys × (Sym2 (Fin k) → ZMod p) := fun X => (Y X,Sym2.lift ⟨B X,hs X⟩)
  have inj : Function.Injective f := by
    intro X X' h
    have hb : B X = B X' := congrArg Subtype.val (Sym2.lift.injective (congrArg Prod.snd h))
    have he : E.shift X.val (B X) = E.shift X'.val (B X') := congrArg Subtype.val (congrArg Prod.fst h)
    rw [hb] at he
    exact Subtype.ext (E.shift_injective _ he)
  have hc := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α := Sym2 (Fin k)),
    Sym2.card,Fintype.card_fin,Nat.card_eq_fintype_card (α := ZMod p),ZMod.card] at hc
  exact hc

theorem regular_mass (hp : p ≠ 2) (hd : 4*k+8 ≤ d)
    (Δ : Fin (k+1) → Point d) (n : ℕ) :
    p^(d*k) * (p^2-1) ≤ regularGramCount Δ p n * p^((k+1).choose 2) * p^2 := by
  obtain ⟨E⟩ := frame_exists (s := k+2) (d := d) p (by omega)
  have hb := E.bad_card (k := k)
  rw [ZMod.card,pow_add,← mul_assoc,mul_comm _ (p^k),mul_assoc] at hb
  have hp0 := (Fact.out : p.Prime).pos
  have hb' := Nat.le_of_mul_le_mul_left hb (by positivity)
  have ht : Nat.card {X : Rows k d (ZMod p) // ¬ E.Good X} +
      Nat.card {X : Rows k d (ZMod p) // E.Good X} = p^(d*k) := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
      Nat.sub_add_cancel (Fintype.card_subtype_le _)]
    simp only [Rows,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul]
  have hu := Nat.mul_le_mul_right (p^2) (good_le_regular E hp Δ n)
  have he := congrArg (· * p^2) ht
  rw [add_mul] at he
  rw [Nat.mul_sub, mul_one]
  omega

end
end LottTheorems.Simplex.GramChart
