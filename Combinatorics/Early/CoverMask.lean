import Early.CoverSearch

/-! Binary representation of the rows that a congruence covers.
The quotient of geometric series puts one bit in each block of m
consecutive positions. We also verify enumeration of a binary set by
deleting its highest remaining bit. -/
namespace Early.Cover.Table

variable {M m r x w : ℕ}

private theorem geo_step (hm : 0 < m) (h : (2^m-1) ∣ 2^M-1) :
    2^(M+m)-1 = (2^m-1) * (2^m * ((2^M-1)/(2^m-1)) + 1) := by
  have hp := Nat.lt_two_pow_self (n := m)
  have hq := Nat.lt_two_pow_self (n := M)
  rw [mul_add,mul_one,mul_left_comm,Nat.mul_div_cancel' h,pow_add]
  have h₁ := Nat.sub_add_cancel (show 1 ≤ 2^M by omega)
  have h₂ := Nat.sub_add_cancel (show 1 ≤ 2^m by omega)
  have hh := congrArg (2^m * ·) h₁
  rw [mul_add,mul_one] at hh
  rw [mul_comm (2^M)]
  omega

private theorem geo_div (hm : 0 < m) (hd : m ∣ M) : (2^m-1) ∣ 2^M-1 := by
  obtain ⟨j,rfl⟩ := hd
  induction j with
  | zero => simp
  | succ j ih =>
    rw [mul_add,mul_one,geo_step hm ih]
    exact dvd_mul_right _ _

theorem mask_step (hm : 0 < m) (hd : m ∣ M) (r : ℕ) :
    mask (M+m) m r = 2^m * mask M m r + 2^r := by
  have hp := Nat.lt_two_pow_self (n := m)
  rw [mask,geo_step hm (geo_div hm hd),Nat.mul_div_cancel_left _ (by omega)]
  unfold mask
  ring

theorem bit_mask (hm : 0 < m) (hd : m ∣ M) (hr : r < m) (x : ℕ) :
    (mask M m r).testBit x = true ↔ x < M ∧ x%m = r := by
  obtain ⟨j,rfl⟩ := hd
  induction j generalizing x with
  | zero => simp [mask]
  | succ j ih =>
    rw [mul_add,mul_one,mask_step hm (dvd_mul_right _ _),
      Nat.testBit_two_pow_mul_add _ (Nat.pow_lt_pow_right (by decide) hr)]
    split
    · rename_i hx
      rw [Nat.testBit_two_pow,decide_eq_true_eq,Nat.mod_eq_of_lt hx]
      omega
    · rename_i hx
      rw [ih,Nat.mod_eq_sub_mod (le_of_not_gt hx)]
      omega

private theorem peel (h : w ≠ 0) :
    w - 2^w.log2 < 2^w.log2 := by
  have hu : w < 2^(w.log2+1) := Nat.lt_log2_self
  rw [pow_succ] at hu
  have := Nat.log2_self_le h
  omega

theorem rows_spec (h : w < 2^M) :
    (rows M w).Nodup ∧ ∀ x, x ∈ rows M w ↔ w.testBit x = true := by
  induction M generalizing w with
  | zero =>
    have he : w = 0 := by simpa using h
    simp [he,rows]
  | succ M ih =>
    rw [rows]
    by_cases hw : w = 0
    · simp [hw]
    rw [if_neg (by simpa using hw)]
    have hm : w.log2 ≤ M := Nat.le_of_lt_succ ((Nat.log2_lt hw).mpr h)
    obtain ⟨hn,hb⟩ := ih ((peel hw).trans_le (Nat.pow_le_pow_right (by decide) hm))
    rw [List.nodup_cons,hb,Nat.testBit_lt_two_pow (peel hw)]
    refine ⟨⟨by decide,hn⟩,fun x => ?_⟩
    rw [List.mem_cons,hb]
    rcases lt_trichotomy x w.log2 with hx|rfl|hx
    · have hh := Nat.testBit_two_pow_add_gt hx (w-2^w.log2)
      rw [Nat.add_sub_of_le (Nat.log2_self_le hw)] at hh
      simp [hh,hx.ne]
    · simp [Nat.testBit_log2 hw]
    · have hu : w < 2^x := (Nat.log2_lt hw).mp hx
      simp [hx.ne',Nat.testBit_lt_two_pow hu,
        Nat.testBit_lt_two_pow ((Nat.sub_le w (2^w.log2)).trans_lt hu)]

end Early.Cover.Table
