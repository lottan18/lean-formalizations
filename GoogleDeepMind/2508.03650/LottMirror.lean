module
public import LottPackedSound
public section

/-!
# Reflection of an interval
A certified upper bound can be reused if the reflected mask of the new
subproblem is contained in the one already verified.
-/
open Papers.arxiv_2508_03650 Finset
namespace Lott.Packed

@[expose] def reflects (v a b : Nat) : Bool :=
  (List.range 300).all fun x =>
    !(a.testBit x) || (decide (x ≤ v ∧ v < 300) && b.testBit (v-x))

theorem mirror {a b k v : Nat} (hb : Bound b k) (hr : reflects v a b = true) :
    Bound a k := by
  intro A hA h
  have ok (x : Nat) (hx : x ∈ A) : (x ≤ v ∧ v < 300) ∧ b.testBit (v-x) = true := by
    obtain ⟨hlt,hm⟩ := h x hx
    have hh := List.all_eq_true.mp hr x (List.mem_range.mpr hlt)
    simpa only [hm,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] using hh
  let B := A.image (fun x => v - x)
  have count : B.card = A.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    have := ok x hx
    have := ok y hy
    dsimp only at he
    omega
  rw [← count]
  apply hb
  · rw [isDiffFreeFinset_def] at hA ⊢
    intro x hx y hy hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    have := ok p hp
    have := ok q hq
    have he : ((v - p : Nat) : ℤ) - (v - q : Nat) = (q : ℤ) - p := by omega
    rw [he]
    exact hA q hq p hp (by omega)
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have hh := ok p hp
    exact ⟨by omega,hh.2⟩

end Lott.Packed

