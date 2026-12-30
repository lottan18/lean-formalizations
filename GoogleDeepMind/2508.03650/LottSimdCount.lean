module
public import LottSimdCore
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Tactic.Ring

/-! Horizontal population counts for packed rows. A mask keeps the
lower half of each block. Two neighboring counts are added in this
field. Their sum fits inside the combined block, so no carry can enter
the next block. -/
public section
namespace Lott.Packed.Simd

theorem stripe_bit {w h d i j : Nat} (hh : h ≤ w) (hj : j < w) :
    (stripe w h d).testBit (w*i+j) = (decide (i < 2^d) && decide (j < h)) := by
  induction d generalizing i with
  | zero =>
    rw [stripe,Nat.testBit_two_pow_sub_one]
    by_cases hi : i = 0
    · simp [hi]
    · have hu := Nat.mul_le_mul_left w (show 1 ≤ i by omega)
      simp [show ¬ w*i+j < h by omega,hi]
  | succ d ih =>
    rw [stripe]
    change ((_ ||| (_ <<< _)) : Nat).testBit _ = _
    rw [Nat.testBit_or,Nat.testBit_shiftLeft,ih,pow_succ]
    by_cases hi : i < 2^d
    · have hu := Nat.mul_le_mul_left w (show i+1 ≤ 2^d from hi)
      rw [Nat.mul_succ] at hu
      simp [show ¬w*i+j ≥ w*2^d by omega,hi,show i < 2^d * 2 by omega]
    · have hu := Nat.mul_le_mul_left w (Nat.le_of_not_lt hi)
      have he : w*i+j-w*2^d = w*(i-2^d)+j := by rw [Nat.mul_sub]; omega
      simp only [hi,decide_false,Bool.false_and,Bool.false_or,
        show w*i+j ≥ w*2^d by omega,decide_true,Bool.true_and,he,ih]
      simp only [show i-2^d < 2^d ↔ i < 2^d * 2 by omega]

theorem field_bits (x p w i : Nat) :
    (field x p w).testBit i = (decide (i < w) && x.testBit (p+i)) := by
  change ((x >>> p) &&& (2^w-1)).testBit i = _
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,Bool.and_comm]

theorem field_eq (x p w : Nat) : field x p w = x / 2^p % 2^w := by
  change (x >>> p) &&& (2^w-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]

private theorem split_mask {h r d : Nat} (hr : r < 2^d) (x : Nat) :
    field (x &&& stripe (2*h) h d) (2*h*r) (2*h) = field x (2*h*r) h := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [field_bits,field_bits,Nat.testBit_and]
  by_cases hi : i < 2*h
  · rw [stripe_bit (by omega) hi]
    simp [hi,hr,Bool.and_comm]
  · simp [hi,show ¬i < h by omega]

private theorem lo_mask {h r d : Nat} (hh : 0 < h) (x : Nat) :
    (x &&& stripe (2*h) h d) % 2^(2*h*(r+1)) < 2^(2*h*(r+1)-1) := by
  let p := 2*h*(r+1)-1
  have he : 2*h*(r+1) = p+1 := by unfold p; rw [Nat.mul_succ]; omega
  have ht : (x &&& stripe (2*h) h d).testBit p = false := by
    have he' : p = 2*h*r+(2*h-1) := by unfold p; rw [Nat.mul_succ]; omega
    rw [Nat.testBit_and,he',stripe_bit (by omega) (by omega)]
    simp [show ¬2*h-1 < h by omega]
  rw [Nat.testBit_eq_decide_div_mod_eq] at ht
  have he' : (x &&& stripe (2*h) h d) / 2^p % 2 = 0 := by
    rw [decide_eq_false_iff_not] at ht
    omega
  change _ < 2^p
  rw [he,Nat.mod_pow_succ,he',Nat.mul_zero,Nat.add_zero]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem div_mask {h d : Nat} (hh : 0 < h) (r x y : Nat) :
    ((x &&& stripe (2*h) h d) + (y &&& stripe (2*h) h d)) / 2^(2*h*r) =
    (x &&& stripe (2*h) h d) / 2^(2*h*r) + (y &&& stripe (2*h) h d) / 2^(2*h*r) := by
  cases r with
  | zero => simp
  | succ r =>
    rw [Nat.add_div (Nat.two_pow_pos _),ite_eq_right,add_zero]
    apply Nat.not_le.mpr
    have hx := lo_mask (r:=r) (d:=d) hh x
    have hy := lo_mask (r:=r) (d:=d) hh y
    conv => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ 2*h*(r+1) by rw [Nat.mul_succ]; omega),pow_succ]
    omega

theorem field_fold {h r d : Nat} (hh : 0 < h) (hr : r < 2^d) (x : Nat) :
    field (fold h d x) (2*h*r) (2*h) =
      field x (2*h*r) h + field x (2*h*r+h) h := by
  have he : field (x >>> h) (2*h*r) h = field x (2*h*r+h) h := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [field_bits,field_bits,Nat.testBit_shiftRight]
    rw [show h + (2*h*r+i) = 2*h*r+h+i by omega]
  have lo (y : Nat) : field y (2*h*r) h < 2^h := by
    rw [field_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hl : field x (2*h*r) h + field (x >>> h) (2*h*r) h < 2^(2*h) := by
    have hg : 2^(h+1) ≤ 2^(2*h) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hg
    exact lt_of_lt_of_le (by have := lo x; have := lo (x >>> h); omega) hg
  change field ((x &&& stripe (2*h) h d) + ((x >>> h) &&& stripe (2*h) h d)) _ _ = _
  rw [field_eq,div_mask hh,Nat.add_mod,← field_eq,← field_eq,
    split_mask hr,split_mask hr,Nat.mod_eq_of_lt hl,he]


open Finset

def weight (x p w : Nat) := ∑ i ∈ range w, (x.testBit (p+i)).toNat

private theorem weight_add (x p u v : Nat) :
    weight x p (u+v) = weight x p u + weight x (p+u) v := by
  simp only [weight,sum_range_add,Nat.add_assoc]

theorem swar_eq {j r : Nat} (hj : j ≤ 10) (hr : r < 2^(18-j)) (x : Nat) :
    field (swar x j) (2^j*r) (2^j) = weight x (2^j*r) (2^j) := by
  induction j generalizing r with
  | zero =>
    simp only [swar,weight,pow_zero,one_mul,sum_range_one,add_zero,field_eq,pow_one]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h := Nat.mod_lt (x/2^r) (by decide : 0 < 2)
    rcases (show x/2^r%2 = 0 ∨ x/2^r%2 = 1 by omega) with h0|h1
    · simp [h0]
    · simp [h1]
  | succ j ih =>
    have hr' : r < 2^(17-j) := by rwa [show 17-j = 18-(j+1) by omega]
    have hc : 2^(18-j) = 2^(17-j)*2 := by
      rw [show 18-j = (17-j)+1 by omega,pow_succ]
    rw [swar,pow_succ',field_fold (Nat.two_pow_pos _) hr',two_mul (2^j),weight_add]
    have h1 := ih (r:=2*r) (by omega) (by omega)
    have h2 := ih (r:=2*r+1) (by omega) (by omega)
    rw [show 2^j * (2*r) = (2^j+2^j)*r by ring] at h1
    rw [show 2^j * (2*r+1) = (2^j+2^j)*r+2^j by ring] at h2
    exact congrArg₂ (·+·) h1 h2

@[expose] def anchors (x r : Nat) := (range 512).filter fun i => x.testBit (512*r+i) = true

set_option exponentiation.threshold 2048 in
theorem count_eq {r : Nat} (hr : r ≤ 511) (x : Nat) :
    (anchors x r).card = field (swar x 9) (512*r) 512 := by
  have ht := swar_eq (j:=9) (r:=r) (by decide) (by change r < 512; omega) x
  change field _ (512*r) 512 = weight _ (512*r) 512 at ht
  rw [ht,anchors,weight]
  have hsum (S : Finset Nat) : S.card = ∑ _ ∈ S, (1 : Nat) := by simp
  rw [hsum,sum_filter]
  apply sum_congr rfl
  intro i _
  cases x.testBit (512*r+i) <;> simp

end Lott.Packed.Simd
