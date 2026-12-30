import Early.SumProductBase
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max

/-! # Normalization for Freiman's theorem

Translate the least element to zero, then divide all differences
by their gcd. Both cardinalities are unchanged. In the cyclic
quotient, the gcd belongs to any subgroup containing the residues
of all the elements. -/

open Finset
open scoped Pointwise
namespace Early.SumProduct.Freiman

theorem gcd_mem {M : ℕ} {B : Finset ℕ} {K : AddSubgroup (ZMod M)}
    (h : ∀ b ∈ B, (b:ZMod M) ∈ K) : ((B.gcd id : ℕ) : ZMod M) ∈ K := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a S _ ih =>
    have ha := h a (mem_insert_self _ _)
    have hb := ih fun b hb => h b (mem_insert_of_mem hb)
    let b := S.gcd id
    rw [Finset.gcd_insert]
    change (Nat.gcd a b : ZMod M) ∈ K
    have he : (Nat.gcd a b : ZMod M) =
        Nat.gcdA a b • (a : ZMod M) + Nat.gcdB a b • (b : ZMod M) := by
      rw [← Int.cast_natCast,Nat.gcd_eq_gcd_ab,Int.cast_add,Int.cast_mul,Int.cast_mul,
        Int.cast_natCast,Int.cast_natCast,zsmul_eq_mul,zsmul_eq_mul,
        mul_comm (a:ZMod M),mul_comm (b:ZMod M)]
    rw [he]
    exact K.add_mem (K.zsmul_mem ha _) (K.zsmul_mem hb _)

private theorem affine_sum (x d : ℕ) (B : Finset ℕ) :
    B.image (fun b => x+b*d) + B.image (fun b => x+b*d) =
      (B+B).image (fun b => x+x+b*d) := by
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,w,hw,rfl⟩ := mem_add.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨a+b,mem_add.mpr ⟨a,ha,b,hb,rfl⟩,by rw [add_mul]; omega⟩
  · intro hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp ht
    exact mem_add.mpr ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,by rw [add_mul]; omega⟩

theorem normalize {A : Finset ℕ} (hp : ∀ a ∈ A, 0 < a) (hk : 2 ≤ A.card) :
    ∃ (x d M : ℕ) (B : Finset ℕ), 0 < x ∧ 0 < d ∧ 0 < M ∧ 0 ∈ B ∧ M ∈ B ∧
      (∀ b ∈ B, b ≤ M) ∧ B.gcd id = 1 ∧ B.card = A.card ∧
      (B+B).card = (A+A).card ∧ A = B.image (fun b => x + b*d) := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  let x := A.min' hA
  have hx : x ∈ A := min'_mem A hA
  have hmin (a) (ha : a ∈ A) : x ≤ a := min'_le A _ ha
  let f := fun a : ℕ => a - x
  have hn : ∃ a ∈ A, f a ≠ 0 := by
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hk
    by_cases h : a = x
    · exact ⟨b,hb,by have := hmin b hb; dsimp [f]; omega⟩
    · exact ⟨a,ha,by have := hmin a ha; dsimp [f]; omega⟩
  let d := A.gcd f
  have hd : 0 < d := Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr hn)
  let B := A.image fun a => f a / d
  have hzero : 0 ∈ B := mem_image.mpr ⟨x,hx,by simp [f]⟩
  have he : A = B.image (fun b => x + b*d) := by
    unfold B
    rw [image_image]
    conv_lhs => rw [← image_id (s := A)]
    apply image_congr
    intro a ha
    change a = x + (f a / d)*d
    rw [Nat.div_mul_cancel (Finset.gcd_dvd ha)]
    exact (Nat.add_sub_of_le (hmin a ha)).symm
  have hi (c : ℕ) : Function.Injective (fun b : ℕ => c+b*d) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hab)
  have hc : B.card = A.card := by rw [he,card_image_of_injective _ (hi x)]
  let M := B.max' ⟨0,hzero⟩
  have hmax (b) (hb : b ∈ B) : b ≤ M := le_max' B _ hb
  have hM : 0 < M := by
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < B.card by omega)
    have ha' := hmax a ha
    have hb' := hmax b hb
    omega
  refine ⟨x,d,M,B,hp x hx,hd,hM,hzero,max'_mem _ _,hmax,?_,hc,?_,he⟩
  · obtain ⟨a,ha,hfa⟩ := hn
    exact (Finset.gcd_eq_gcd_image (s:=A) (f:=fun a => f a / d)).symm.trans
      (Finset.gcd_div_eq_one ha hfa)
  · rw [he,affine_sum,card_image_of_injective _ (hi (x+x))]

end Early.SumProduct.Freiman
