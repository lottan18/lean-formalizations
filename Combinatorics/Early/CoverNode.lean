import Early.CoverMask
import Early.CoverStabilizer

/-! Invariants after a partial list of moduli has been assigned
residues. The rows covered exactly once will test irredundancy. -/
open Finset
namespace Early.Cover.Table

def Node.sys (s : Node) := s.prefixRev.toFinset

def Single (S : System) (x : ℕ) := ∃ c ∈ S, Meets x c ∧ ¬ Covered (S.erase c) x

structure Well (M : ℕ) (s : Node) : Prop where
  valid : Valid s.sys
  distinct : Distinct s.sys
  period_eq : s.P = period s.sys
  period_dvd : s.P ∣ M
  holes : ∀ x, s.holes.testBit x = true ↔ x < M ∧ ¬ Covered s.sys x
  single : ∀ x, s.single.testBit x = true ↔ x < M ∧ Single s.sys x
  stabilizes : Stabilizes M s.P s.sys s.H

variable {M m r x : ℕ} {s : Node} {S : System} {c d : Class}

theorem start_well (hm : 0 < M) : Well M (start M) := by
  refine ⟨?_,?_,?_,one_dvd _,?_,?_,?_⟩
  · simp [Valid,Node.sys,start]
  · simp [Distinct,Node.sys,start]
  · simp [period,Node.sys,start]
  · simp [Node.sys,start,Covered]
  · simp [Node.sys,start,Single]
  · simpa [Node.sys,start] using start_stabilizes hm

theorem covered_insert : Covered (insert c S) x ↔ Meets x c ∨ Covered S x := by
  simp [Covered]

theorem single_insert (hc : c ∉ S) :
    Single (insert c S) x ↔ (Single S x ∧ ¬ Meets x c) ∨ (¬ Covered S x ∧ Meets x c) := by
  constructor
  · rintro ⟨d,hd,hx,hu⟩
    rcases mem_insert.mp hd with rfl|hd
    · rw [erase_insert hc] at hu
      exact Or.inr ⟨hu,hx⟩
    · rw [erase_insert_of_ne (show c ≠ d from fun he => hc (he.symm ▸ hd)),covered_insert] at hu
      exact Or.inl ⟨⟨d,hd,hx,fun h => hu (Or.inr h)⟩,fun h => hu (Or.inl h)⟩
  · rintro (⟨⟨d,hd,hx,hu⟩,hn⟩|⟨hu,hx⟩)
    · refine ⟨d,mem_insert_of_mem hd,hx,?_⟩
      rw [erase_insert_of_ne (show c ≠ d from fun he => hc (he.symm ▸ hd)),covered_insert]
      exact not_or.mpr ⟨hn,hu⟩
    · exact ⟨c,mem_insert_self _ _,hx,by rwa [erase_insert hc]⟩

theorem Single.private_row (h : Single S x) (hc : c ∈ S) (hx : Meets x c) :
    ¬ Covered (S.erase c) x := by
  obtain ⟨d,hd,_,hn⟩ := h
  by_cases he : c = d
  · rwa [he]
  · exact (hn ⟨c,mem_erase.mpr ⟨he,hc⟩,hx⟩).elim

@[simp] theorem sys_step (M m r : ℕ) (s : Node) :
    (step M s m r).sys = insert (r,m) s.sys := by simp [Node.sys,step]

theorem Well.period_pos (h : Well M s) : 0 < s.P :=
  h.period_eq.symm ▸ h.valid.period_pos

theorem Well.divides (h : Well M s) : divides s.sys M :=
  fun _ hc => (divides_period hc).trans (h.period_eq ▸ h.period_dvd)

theorem Well.rows (h : Well M s) :
    (Table.rows M s.holes).Nodup ∧
      ∀ x, x ∈ Table.rows M s.holes ↔ x < M ∧ ¬ Covered s.sys x := by
  have hl : s.holes < 2^M := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    exact Bool.eq_false_iff.mpr (fun ht => (h.holes i).mp ht |>.1 |>.not_ge hi)
  obtain ⟨hn,hb⟩ := rows_spec hl
  exact ⟨hn,fun x => (hb x).trans (h.holes x)⟩

private theorem without (u v x : ℕ) :
    (u ^^^ (u &&& v)).testBit x = true ↔ u.testBit x = true ∧ ¬ v.testBit x = true := by
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases u.testBit x <;> cases v.testBit x <;> decide

theorem Well.next (h : Well M s) (hm : 2 ≤ m) (hd : m ∣ M)
    (hf : m ∉ s.sys.image Prod.snd) (hr : r < m) : Well M (step M s m r) := by
  have hn : (r,m) ∉ s.sys := fun hc => hf (mem_image_of_mem _ hc)
  have hp : 0 < m := by omega
  have he : (step M s m r).P = s.P.lcm m := rfl
  have hb (x : ℕ) := bit_mask hp hd hr x
  constructor
  · rw [sys_step]
    intro c hc
    rcases mem_insert.mp hc with rfl|hc
    · exact ⟨hm,hr⟩
    · exact h.valid c hc
  · rw [sys_step]
    intro c hc d hd' hc'
    rcases mem_insert.mp hc with rfl|hc <;> rcases mem_insert.mp hd' with rfl|hd'
    · rfl
    · exact (hf (mem_image.mpr ⟨d,hd',hc'.symm⟩)).elim
    · exact (hf (mem_image.mpr ⟨c,hc,hc'⟩)).elim
    · exact h.distinct hc hd' hc'
  · rw [sys_step,he,h.period_eq,period,period,lcm_insert]
    exact Nat.lcm_comm _ _
  · exact Nat.lcm_dvd h.period_dvd hd
  · intro x
    rw [sys_step,covered_insert]
    simp only [step,without,h.holes,hb,Meets]
    tauto
  · intro x
    rw [sys_step,single_insert hn]
    simp only [step,Nat.testBit_or,Bool.or_eq_true,without,h.single,Nat.testBit_and,
      Bool.and_eq_true,h.holes,hb,Meets]
    tauto
  · rw [sys_step]
    exact (h.stabilizes.lift h.period_pos hp h.valid h.period_eq h.period_dvd).step hp hd r


theorem private_exists (h : Covers S) (hi : Irredundant S)
    (hm : 0 < M) (hd : divides S M) (hc : c ∈ S) :
    ∃ x < M, Meets x c ∧ ¬ Covered (S.erase c) x := by
  have he := hi c hc
  rw [finite_test hm (fun d hd' => hd d (mem_erase.mp hd').2)] at he
  push Not at he
  obtain ⟨x,hx,hx'⟩ := he
  obtain ⟨d,hd',hu⟩ := h x
  have hdc : d = c := by_contra fun hne => hx' ⟨d,mem_erase.mpr ⟨hne,hd'⟩,hu⟩
  exact ⟨x,mem_range.mp hx,hdc ▸ hu,hx'⟩

theorem Well.covers (h : Well M s) (hm : 0 < M) : s.holes = 0 ↔ Covers s.sys := by
  constructor
  · intro hz
    rw [finite_test hm h.divides]
    intro x hx
    by_contra hn
    have he := (h.holes x).mpr ⟨mem_range.mp hx,hn⟩
    simp [hz] at he
  · intro hc
    by_contra hn
    obtain ⟨x,hx⟩ := Nat.exists_testBit_of_ne_zero hn
    exact ((h.holes x).mp hx).2 (hc x)

theorem Well.test_private (h : Well M s) (hc : c ∈ s.sys) :
    s.single &&& mask M c.2 c.1 ≠ 0 ↔
      ∃ x < M, Meets x c ∧ ¬ Covered (s.sys.erase c) x := by
  have hb := bit_mask (by have := h.valid _ hc; omega) (h.divides _ hc) (h.valid _ hc).2
  constructor
  · intro hn
    obtain ⟨x,hx⟩ := Nat.exists_testBit_of_ne_zero hn
    rw [Nat.testBit_and,Bool.and_eq_true,h.single,hb] at hx
    exact ⟨x,hx.1.1,hx.2.2,hx.1.2.private_row hc hx.2.2⟩
  · rintro ⟨x,hx,he,hn⟩ hz
    have ht : (s.single &&& mask M c.2 c.1).testBit x = true := by
      rw [Nat.testBit_and,Bool.and_eq_true,h.single,hb]
      exact ⟨⟨hx,c,hc,he,hn⟩,hx,he⟩
    simp [hz] at ht

theorem done_spec : done M s ↔ s.holes = 0 ∧ s.P = M ∧
    (∃ c ∈ s.sys, ¬ 2 ∣ c.2) ∧ ∀ c ∈ s.sys, s.single &&& mask M c.2 c.1 ≠ 0 := by
  simp [done,Node.sys,Nat.dvd_iff_mod_eq_zero,and_assoc]

theorem Well.finished (h : Well M s) (hm : 0 < M) :
    done M s ↔ period s.sys = M ∧ Member s.sys.card s.sys ∧ (∃ c ∈ s.sys, ¬ 2 ∣ c.2) := by
  rw [done_spec,h.covers hm,h.period_eq]
  constructor
  · rintro ⟨hc,hp,ho,hi⟩
    refine ⟨hp,⟨h.valid,h.distinct,rfl,hc,fun c ht hu => ?_⟩,ho⟩
    obtain ⟨x,_,_,hn⟩ := (h.test_private ht).mp (hi c ht)
    exact hn (hu x)
  · rintro ⟨hp,⟨_,_,_,hc,hi⟩,ho⟩
    exact ⟨hc,hp,ho,fun c ht => (h.test_private ht).mpr (private_exists hc hi hm h.divides ht)⟩

theorem choice_spec (hp : 0 < m) (hr : r ∈ choices M s m) :
    r < m ∧ allowed s m r := by
  obtain ⟨hx,ha⟩ := List.mem_filter.mp hr
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hx)
  exact ⟨Nat.mod_lt _ hp,ha⟩

end Early.Cover.Table
