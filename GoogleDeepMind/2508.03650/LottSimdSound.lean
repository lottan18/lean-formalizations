module
public import LottSimdCount
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.IntervalCases

/-! Soundness of the parallel cover check. For a leaf in a selected row,
each occupied anchor gives one label. Reading these labels in any order
produces an ordinary packed clique cover for the same candidate mask.
The induction on branches then uses the original combination rule. -/

public section
open Finset
namespace Lott.Packed.Simd

private def label (z : Batch) (p : Nat) : Nat :=
  (z.a.testBit p).toNat + 2*(z.b.testBit p).toNat +
  4*(z.c.testBit p).toNat + 8*(z.d.testBit p).toNat + 16*(z.e.testBit p).toNat

private theorem decode : ∀ n : Fin 32,
    (n.val.testBit 0).toNat + 2*(n.val.testBit 1).toNat +
    4*(n.val.testBit 2).toNat + 8*(n.val.testBit 3).toNat +
    16*(n.val.testBit 4).toNat = n.val := by decide +kernel

private theorem take_bit {x v i p : Nat} (hp : (stripe 512 300 9).testBit p = true)
    (h : (requireBit v i x).testBit p = true) : x.testBit p = v.testBit i := by
  unfold requireBit at h
  split at h
  · exact h.trans ‹v.testBit i = true›.symm
  · change (x ^^^ stripe 512 300 9).testBit p = true at h
    rw [Nat.testBit_xor,hp] at h
    cases he : x.testBit p <;> cases he' : v.testBit i <;> simp_all

private theorem mark_bit {z : Batch} {v p : Nat} (hv : 0 < v) (hu : v < 32)
    (h : (mark z v).testBit p = true) :
    (stripe 512 300 9).testBit p = true ∧
      (active z).testBit p = true ∧ label z p = v := by
  simp only [mark,show ∀ x y : Nat, Nat.land x y = x &&& y from fun _ _ => rfl,
    Nat.testBit_and,Bool.and_eq_true] at h
  obtain ⟨hp,ha,hb,hc,hd,he⟩ := h
  have hl : label z p = v := by
    unfold label
    rw [take_bit hp ha,take_bit hp hb,take_bit hp hc,take_bit hp hd,take_bit hp he]
    exact decode ⟨v,hu⟩
  refine ⟨hp,?_,hl⟩
  by_contra hn
  simp only [active,show ∀ x y : Nat, Nat.lor x y = x ||| y from fun _ _ => rfl,
    Nat.testBit_or,Bool.or_eq_true,not_or] at hn
  obtain ⟨h1,h2,h3,h4,h5⟩ := hn
  simp [label,h1,h2,h3,h4,h5] at hl
  omega

private def good (s : Nat × Nat × Nat) :=
  0 < s.1 ∧ s.1 < 32 ∧ s.2.1 ≤ s.2.2 ∧ s.2.2 < 300 ∧
    (shape (s.1-1)).testBit 0 = true ∧
    (shape (s.1-1)).testBit s.2.1 = true ∧
    (shape (s.1-1)).testBit s.2.2 = true

private instance : DecidablePred good := fun s => by unfold good; infer_instance

private theorem shapes_good : ∀ s ∈ shapes, good s := by decide +kernel

private def tok (z : Batch) (r i : Nat) := 32*i + (label z (512*r+i) - 1)

private theorem anchor_hit {z : Batch} {v d m r x : Nat} (h0 : 0 < v) (hv : v < 32)
    (hd : d ≤ m) (hm : m < 300) (hb : (shape (v-1)).testBit d = true) (hx : x < 300)
    (h : (restricted z v m <<< d).testBit (512*r+x) = true) :
    ∃ i ∈ anchors (active z) r, (slot (tok z r i)).testBit x = true := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh : (mark z v &&& stripe 512 (if m ≤ 212 then 300 else 212) 9).testBit
      (512*r+x-d) = true := h.2
  rw [Nat.testBit_and,Bool.and_eq_true] at hh
  obtain ⟨_,ha,hl⟩ := mark_bit h0 hv hh.1
  have hp := hh.2
  have hd' : d ≤ x := by
    by_contra! hn
    have he : 512*r+x-d = 512*(r-1)+(512+x-d) := by omega
    rw [he,stripe_bit (by split <;> decide) (by omega),Bool.and_eq_true,decide_eq_true_eq,
      decide_eq_true_eq] at hp
    split at hp <;> omega
  have he : 512*r+x-d = 512*r+(x-d) := by omega
  rw [he] at ha hl
  refine ⟨x-d,mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩,?_⟩
  have hm : tok z r (x-d) = 32*(x-d)+(v-1) := by rw [tok,hl]
  change (shape (tok z r (x-d) % 32) <<< ((tok z r (x-d) / 32)%512)).testBit x = true
  rw [hm,show (32*(x-d)+(v-1))%32 = v-1 by omega,
    show ((32*(x-d)+(v-1))/32)%512 = x-d by omega,
    Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    show x-(x-d) = d by omega]
  exact ⟨by omega,hb⟩

private theorem render_hit {z : Batch} {r x : Nat} (hx : x < 300)
    {ts : List (Nat × Nat × Nat)} (ht : ∀ s ∈ ts, good s)
    (h : (render z ts).testBit (512*r+x) = true) :
    ∃ i ∈ anchors (active z) r, (slot (tok z r i)).testBit x = true := by
  induction ts with
  | nil => simp [render] at h
  | cons s ts ih =>
    obtain ⟨v,u,w⟩ := s
    obtain ⟨h0,hv,hu,hw,hb,hb',hb''⟩ := ht _ List.mem_cons_self
    simp only [render,show ∀ x y : Nat, Nat.lor x y = x ||| y from fun _ _ => rfl,
      Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with (h|h|h)|h
    · apply anchor_hit (z:=z) h0 hv (Nat.zero_le _) hw hb hx
      simpa using h
    · exact anchor_hit h0 hv hu hw hb' hx h
    · exact anchor_hit h0 hv le_rfl hw hb'' hx h
    · exact ih (fun s hs => ht s (List.mem_cons_of_mem _ hs)) h

private theorem pack (f : Nat → Nat) (k : Nat) :
    ∃ w : Nat, ∀ i < k, (w >>> (14*i)) % 16384 = f i % 16384 := by
  induction k generalizing f with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨w,hw⟩ := ih (fun i => f (i+1))
    refine ⟨f 0 % 16384 + 16384*w,fun i hi => ?_⟩
    cases i with
    | zero => simp
    | succ i =>
      rw [show 14*(i+1) = 14+14*i by omega,Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow _ 14,show 2^14 = 16384 by decide,
        Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)),
        zero_add]
      exact hw _ (by omega)

private theorem slot_mod {x y : Nat} (h : x%16384 = y%16384) : slot x = slot y := by
  rw [slot,slot,show x%32 = y%32 by omega,show x/32%512 = y/32%512 by omega]

private theorem run_hit {k i x c : Nat} (hi : i < k)
    (h : (slot (c >>> (14*i))).testBit x = true) :
    (run k c).testBit x = true := by
  induction k generalizing c i with
  | zero => omega
  | succ k ih =>
    rw [run]
    change (slot c ||| run k (c >>> 14)).testBit x = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    cases i with
    | zero => left; simpa using h
    | succ i =>
      right
      rw [show 14*(i+1) = 14+14*i by omega,Nat.shiftRight_add] at h
      exact ih (i:=i) (by omega) h

private theorem block_hit {i x c : Nat} (hi : i < 8)
    (h : (slot (c >>> (14*i))).testBit x = true) :
    (block c).testBit x = true := by
  simp only [block,show ∀ x y : Nat, Nat.lor x y = x ||| y from fun _ _ => rfl,
    Nat.testBit_or,Bool.or_eq_true]
  interval_cases i
  · simp only [Nat.mul_zero,Nat.shiftRight_zero] at h; exact (.inl (.inl (.inl h)))
  · exact (.inl (.inl (.inr h)))
  · exact (.inl (.inr (.inl h)))
  · exact (.inl (.inr (.inr h)))
  · exact (.inr (.inl (.inl h)))
  · exact (.inr (.inl (.inr h)))
  · exact (.inr (.inr (.inl h)))
  · exact (.inr (.inr (.inr h)))

private theorem blocks_hit {r k i x c : Nat} (hi : i < r + 8*k)
    (h : (slot (c >>> (14*i))).testBit x = true) :
    (blocks r k c).testBit x = true := by
  induction k generalizing c i with
  | zero => rw [blocks]; exact run_hit hi h
  | succ k ih =>
    rw [blocks]
    change (block c ||| blocks r k (c >>> 112)).testBit x = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases h8 : i < 8
    · exact .inl (block_hit h8 h)
    right
    rw [show 14*i = 112 + 14*(i-8) by omega,Nat.shiftRight_add] at h
    exact ih (i:=i-8) (by omega) h

set_option exponentiation.threshold 512 in
private theorem leaf {z : Batch} {r a k : Nat} (hr : r ≤ 511) (ha : a ≤ full)
    (hk : field (swar (active z) 9) (512*r) 512 ≤ k)
    (h : (render z shapes >>> (512*r)) &&& a = a) : Valid a k := by
  rw [←count_eq hr] at hk
  let A := anchors (active z) r
  let f (i : Nat) := if h : i < A.card then tok z r (A.equivFin.symm ⟨i,h⟩).val else 0
  obtain ⟨w,hw⟩ := pack f k
  refine ⟨.leaf w,?_⟩
  rw [verify,Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro x
  change (cover k w &&& a).testBit x = _
  rw [Nat.testBit_and]
  by_cases hbit : a.testBit x = true
  · rw [hbit,Bool.and_true]
    have hx : x < 300 := by
      by_contra! hh
      have hu : a < 2^x := (ha.trans_lt (by decide +kernel : full < 2^300)).trans_le
        (Nat.pow_le_pow_right (by decide) hh)
      rw [Nat.testBit_lt_two_pow hu] at hbit
      contradiction
    have hy := hbit
    rw [← h,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at hy
    obtain ⟨i,hi,hit⟩ := render_hit hx shapes_good hy.1
    let j := A.equivFin ⟨i,hi⟩
    have hj : j.val < k := j.isLt.trans_le hk
    have he : f j.val = tok z r i := by
      simp only [f,dite_eq_left j.isLt,Fin.eta,j,Equiv.symm_apply_apply]
    unfold cover
    apply blocks_hit (i:=j.val) (by omega)
    rw [slot_mod (hw _ hj),he]
    exact hit
  · simp [hbit]

theorem valid {z : Batch} {a k : Nat} {t : Tree} (h : check z a k t = true) : Valid a k := by
  unfold check at h
  induction t generalizing a k with
  | leaf r =>
    simp only [verifyRows,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
    exact leaf h.1.1 h.1.2 h.2.1 h.2.2
  | node v l r il ir =>
    simp only [verifyRows,Bool.and_eq_true,Nat.ble_eq] at h
    exact combine h.1.2 h.1.1 rfl rfl (il h.2.1) (ir h.2.2)

theorem Proved.valid {a k : Nat} (h : Proved a k) : Valid a k := by
  obtain ⟨z,t,ht⟩ := h
  exact Simd.valid ht

theorem Certified.valid {a k : Nat} (h : Certified a k) : Valid a k := by
  induction h with
  | batch h => exact h.valid
  | single h => exact h
  | combine hv hk hi he _ _ il ir => exact Lott.Packed.combine hv hk hi he il ir

end Lott.Packed.Simd
