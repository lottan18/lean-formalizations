import Early.SumIndexWalk

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Index
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {U S X Y : Finset G}

theorem Step.coordinate {M : ℕ} [NeZero M] {S : Finset (ZMod M)}
    (h : Step S) (h0 : 0 ∈ S) (hk : 2 ≤ S.card) (hspace : 2*S.card < M) :
    Coordinate S := by
  obtain ⟨d,hd,hg⟩ := h
  have hp : S ≠ univ := by
    intro e
    rw [e,card_univ,ZMod.card] at hk hspace
    omega
  obtain ⟨a,ha,hn⟩ := exit hd ⟨0,h0⟩ hp
  obtain ⟨u,hu⟩ := multiplier hd
  let f (x : ZMod M) := (u*(a-x)).val
  have hf : ∀ x ∈ S, f x < S.card := by
    apply walk hd hp ha hn hg f (by simp [f])
    intro x
    have he : u*(a-x) = u*(a-(d+x))+1 := by rw [← hu,← mul_add]; congr 1; abel
    unfold f
    rw [he]
    have h₁ : (1 : ZMod M).val ≤ 1 := by
      simpa using (ZMod.val_natCast_of_lt (show 1 < M by omega)).le
    exact (ZMod.val_add_le _ _).trans (Nat.add_le_add_left h₁ _)
  let w (z : ZMod M) : ℝ := ((u*(a+a-z)).val:ℝ) - f 0 - f 0
  have hw (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      w (x+y) = (f x:ℝ) + f y - f 0 - f 0 := by
    have he : u*(a+a-(x+y)) = u*(a-x)+u*(a-y) := by
      rw [← mul_add]
      congr 1
      abel
    have hl : f x + f y < M := by
      have := hf x hx
      have := hf y hy
      omega
    unfold w
    rw [he,ZMod.val_add_of_lt hl,Nat.cast_add]
  have hw' (x) (hx : x ∈ S) : w x = (f x:ℝ) - f 0 := by
    simpa using hw x hx 0 h0
  obtain ⟨x,hx,hx'⟩ := exists_mem_ne hk 0
  refine ⟨w,by simp [hw' _ h0],⟨x,hx,?_⟩,?_⟩
  · rw [hw' x hx]
    intro e
    have ef : f x = f 0 := by exact_mod_cast sub_eq_zero.mp e
    have he := congrArg (d * ·) (ZMod.val_injective M ef)
    change d * (u*(a-x)) = d * (u*(a-0)) at he
    rw [← mul_assoc,← mul_assoc,mul_comm d u,hu,one_mul,one_mul] at he
    exact hx' (sub_right_inj.mp he)
  intro x hx y hy
  rw [hw x hx y hy,hw' x hx,hw' y hy]
  abel

end Early.SumProduct.Index
end
