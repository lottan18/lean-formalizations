import Early.SumIndexDilation
import Early.SumProductInverse

/-! The modular coordinate supplies the second planar coordinate.
The two endpoints have equal weight. A nonzero weight inside the
interval therefore gives a second ray, so the planar equality
argument applies. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct
namespace Index
open Freiman
variable {M : ℕ} {A : Finset ℕ}

def realSet (A : Finset ℕ) := A.image (fun x : ℕ => (x:ℝ))

theorem real_card (A : Finset ℕ) : (realSet A).card = A.card :=
  card_image_of_injective _ Nat.cast_injective

theorem real_sum (A : Finset ℕ) : (realSet A + realSet A).card = (A+A).card := by
  have he : realSet A + realSet A = realSet (A+A) :=
    (image_add (Nat.castRingHom ℝ) (s:=A) (t:=A)).symm
  rw [he,real_card]

theorem normalized_two (hz : 0 ∈ A) (hu : M ∈ A) (hb : ∀ a ∈ A, a ≤ M)
    (hg : A.gcd id = 1) (hk : 7 ≤ A.card) (hd : 2*A.card ≤ M+1)
    (hs : (A+A).card ≤ 3*A.card-3) : TwoAP (realSet A) := by
  let _ : NeZero M := ⟨by omega⟩
  obtain ⟨w,hw,⟨x,hx,hx'⟩,ha⟩ := dilation hz hu hb hg hk hd hs
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  let v (z : ℝ) := w (red M ⌊z⌋₊)
  have hv (n : ℕ) : v n = w (red M n) := by simp [v]
  let B := (realSet A).erase 0
  have h0 : 0 ∈ realSet A := mem_image.mpr ⟨0,hz,Nat.cast_zero⟩
  have he : insert 0 B = realSet A := insert_erase h0
  have hp : ∀ b ∈ B, 0 < b := by
    intro b hb'
    obtain ⟨hn,hm⟩ := mem_erase.mp hb'
    obtain ⟨n,_,rfl⟩ := mem_image.mp hm
    exact lt_of_le_of_ne (Nat.cast_nonneg _) hn.symm
  have hav : AdditiveOn v B := by
    intro a ha' b hb'
    obtain ⟨u,hu',rfl⟩ := mem_image.mp (mem_erase.mp ha').2
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_erase.mp hb').2
    rw [← Nat.cast_add,hv,hv,hv,map_add]
    exact ha _ (mem_image_of_mem _ hu') _ (mem_image_of_mem _ hj)
  have hi0 : i ≠ 0 := fun e => hx' (by rw [e,map_zero,hw])
  have him : (i:ℝ) ∈ B := mem_erase.mpr ⟨by exact_mod_cast hi0,mem_image_of_mem _ hi⟩
  have hm : (M:ℝ) ∈ B := mem_erase.mpr ⟨Nat.cast_ne_zero.mpr (by omega),mem_image_of_mem _ hu⟩
  have hslope : 1 < (B.image (fun b => v b / b)).card := by
    apply one_lt_card.mpr
    refine ⟨_,mem_image_of_mem _ him,_,mem_image_of_mem _ hm,?_⟩
    simp only [hv,show red M M = 0 from ZMod.natCast_self M,hw,zero_div]
    exact div_ne_zero hx' (hp _ him).ne'
  obtain ⟨n,hc⟩ := Nat.exists_eq_succ_of_ne_zero (show
    (B.image (fun b => v b / b)).card ≠ 0 by omega)
  obtain ⟨R⟩ := Fan.make hp hav hc
  have hsize : B.card + 1 = A.card := (card_erase_add_one h0).trans (real_card A)
  rw [← he]
  apply R.two (by omega) _ (by omega)
  unfold Fan.Rows.tight
  rw [he,real_sum]
  omega

end Index
end Early.SumProduct
end
