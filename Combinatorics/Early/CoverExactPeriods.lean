import Early.CoverBound

/-! Restricting Table 1 to exact periods. Each list of multiples uses
the weight bound of Proposition 3.1. The lcm is even, has a nontrivial
odd divisor by primitivity, and admits at least k divisors above 1. -/
open Finset
namespace Early.Cover.Table

def multiples : ℕ → List ℕ
  | 5 => [5,9,12,16]
  | 6 => [10,18,24,32]
  | 7 => [7,15,27,20,36,48,64]
  | 8 => [14,30,54,40,72,96,128]
  | 9 => [25,21,45,81,28,60,108,80,144,192,256]
  | 10 => [50,42,90,162,56,120,216,160,288,384,512]
  | _ => []

def candidates : ℕ → List ℕ
  | 5 => [12]
  | 6 => [24]
  | 7 => [24,36,48]
  | 8 => [36,48,72,96]
  | 9 => [48,60,72,80,96,108,144,192]
  | 10 => [60,72,90,96,108,120,144,160,192,216,288,384]
  | _ => []

def admissible (k n : ℕ) : Bool :=
  n%2 == 0 && decide (k ≤ (mods n).length) && (mods n).any (fun m => m%2 != 0)

def verified (k : ℕ) : Bool :=
  dominates k (multiples k) &&
  (multiples k).all (fun M => decide (0 < M) &&
    (List.range (M+1)).all (fun n =>
      if M%n == 0 && admissible k n then (candidates k).contains n else true))

variable {k n : ℕ} {S : System}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem verify (hl : 5 ≤ k) (hk : k ≤ 10) : verified k := by
  interval_cases k <;> decide +kernel

theorem period_admissible (h : Member k S) (hk : k ≤ 10) (hp : Primitive k S) :
    admissible k (period S) := by
  have hu : S.image Prod.snd ⊆ (mods (period S)).toFinset := by
    intro m hm
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hm
    exact List.mem_toFinset.mpr ((mem_mods h.1.period_pos).mpr ⟨(h.1 c hc).1,divides_period hc⟩)
  have hl := (card_le_card hu).trans (List.toFinset_card_le _)
  rw [card_image_of_injOn h.2.1,h.2.2.1] at hl
  obtain ⟨c,hc,he⟩ := min_two h.1 h.2.1 h.2.2.2.1 (h.2.2.1.le.trans hk)
  obtain ⟨d,hd,ho⟩ := (primitive_iff_odd h hk).mp hp
  rw [admissible,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,←Nat.dvd_iff_mod_eq_zero,
    decide_eq_true_eq,List.any_eq_true]
  exact ⟨⟨he ▸ divides_period hc,hl⟩,d.2,List.mem_toFinset.mp (hu (mem_image_of_mem _ hd)),
    by simpa [Nat.dvd_iff_mod_eq_zero] using ho⟩

theorem period_candidate (h : Member k S) (hk : k ≤ 10) (hp : Primitive k S) :
    period S ∈ candidates k := by
  have hl := (five_lower h.1 h.2.1 h.2.2.2.1).trans h.2.2.1.le
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (verify hl hk)
  obtain ⟨M,hM,hd⟩ := small_period h.1.period_pos
    ((proposition_3_1 h.1 h.2.2.2.1 h.2.2.2.2).trans h.2.2.1.le) (by omega) ha
  obtain ⟨hm,hs⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hb M hM)
  have hu := List.all_eq_true.mp hs (period S)
    (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (of_decide_eq_true hm) hd)))
  rw [if_pos (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd),
    period_admissible h hk hp⟩)] at hu
  exact List.contains_iff_mem.mp hu

end Early.Cover.Table
