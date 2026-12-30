import SchurLike.Main
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! The coloring following (2). The color of n is ν₂(n), numbered
from zero. Its class is 2^c modulo 2^(c+1). -/
open Finset
noncomputable section
namespace SchurLike
variable {r m N : ℕ}

def dyadic (hr : 1 ≤ r) (n : ℕ) : Fin r :=
  if h : padicValNat 2 n < r then ⟨padicValNat 2 n,h⟩ else ⟨0,hr⟩

lemma dyadic_residue {hr : 1 ≤ r} (hn : N < 2^r) {c : Fin r} {n : ℕ}
    (hg : Good (dyadic hr) N c n) : n ≡ 2^c.val [MOD 2^c.val * 2] := by
  obtain ⟨hn',hc⟩ := hg
  obtain ⟨hp,hb⟩ := mem_Icc.mp hn'
  have hd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have hlt : padicValNat 2 n < r := by
    by_contra! h
    exact (hb.trans_lt hn).not_ge ((Nat.pow_le_pow_right (by decide) h).trans (Nat.le_of_dvd hp hd))
  have hval : c.val = padicValNat 2 n := by
    rw [← hc,dyadic,dif_pos hlt]
  have hx : ¬ 2^(padicValNat 2 n+1) ∣ n := pow_succ_padicValNat_not_dvd (by omega)
  rw [← hval] at hd hx
  obtain ⟨k,hk⟩ := hd
  have h2 : ¬ 2 ∣ k := fun h => hx (by rw [pow_succ,hk]; exact mul_dvd_mul_left _ h)
  have hm : k ≡ 1 [MOD 2] := by
    have : k % 2 ≠ 0 := fun h => h2 (Nat.dvd_of_mod_eq_zero h)
    change k % 2 = 1
    omega
  rw [hk]
  simpa only [mul_one] using hm.mul_left' (2^c.val)

lemma dyadic_sum {hr : 1 ≤ r} (hn : N < 2^r) {c : Fin r} {l : List ℕ}
    (hg : ∀ a ∈ l, Good (dyadic hr) N c a) :
    l.sum ≡ l.length * 2^c.val [MOD 2^c.val * 2] := by
  induction l with
  | nil => simp [Nat.ModEq]
  | cons a l ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,add_comm (l.length * _)]
    exact (dyadic_residue hn (hg a List.mem_cons_self)).add
      (ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)))

theorem dyadic_free (hr : 1 ≤ r) (hn : N < 2^r) (m : ℕ) :
    ¬Solution (dyadic hr) N m := by
  rintro ⟨c,x,y,hx,hy,h1,h2,he⟩
  have h := dyadic_sum hn h1
  rw [he,hx,Nat.succ_mul] at h
  have h' := dyadic_sum hn h2
  rw [hy] at h'
  have hm := h.symm.trans h'
  have hc : 2^c.val ≡ 0 [MOD 2^c.val * 2] :=
    Nat.ModEq.add_left_cancel (Nat.ModEq.refl (m * 2^c.val)) (by simpa only [add_zero] using hm)
  have hpos : 0 < (2:ℕ)^c.val := by positivity
  have hh := Nat.le_of_dvd hpos (Nat.modEq_zero_iff_dvd.mp hc)
  omega

theorem lower_bound (hr : 1 ≤ r) (hm : 1 ≤ m) : 2^r ≤ S m r := by
  by_contra! h
  exact dyadic_free hr h m (S_spec hm r (dyadic hr))

end SchurLike
