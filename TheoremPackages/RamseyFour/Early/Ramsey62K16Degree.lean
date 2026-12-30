import Early.Ramsey62K16Rows
import Mathlib.Algebra.Group.Action.Defs

/-! Equality in the elementary degree recursion 2, 5, 16.
Every vertex in a color neighborhood has two neighbors in each
of its other two colors within that neighborhood. -/
open Finset
namespace Early.Ramsey.FKR.K16

abbrev Coloring := P → P → D
def nb (c : Coloring) (i : D) (x : P) := univ.filter fun y => x ≠ y ∧ c x y=i

variable {c : Coloring} {i j : D} {x y z : P}

@[simp] lemma mem_nb : y ∈ nb c i x ↔ x ≠ y ∧ c x y=i := by simp [nb]

lemma flip (h : Good c) (hy : y ∈ nb c i x) : x ∈ nb c i y := by
  obtain ⟨hxy,e⟩ := mem_nb.mp hy
  exact mem_nb.mpr ⟨hxy.symm,(h.symm _ _).trans e⟩

lemma avoid (h : Good c) (hy : y ∈ nb c i x) (hz : z ∈ nb c i x)
    (hn : y ≠ z) : c y z ≠ i := by
  obtain ⟨hxy,e⟩ := mem_nb.mp hy
  obtain ⟨hxz,f⟩ := mem_nb.mp hz
  exact fun g => h.mono hxy hxz hn (e.trans f.symm) (e.trans g.symm)

lemma block_disjoint (hy : y ∈ nb c i x) (hz : z ∈ nb c j x) (hij : i ≠ j) : y ≠ z := by
  rintro rfl
  exact hij ((mem_nb.mp hy).2.symm.trans (mem_nb.mp hz).2)

lemma partition_eq (s : Finset P) (x : P) (hx : x ∈ s) (t : Finset D)
    (ht : ∀ y ∈ s, x ≠ y → c x y ∈ t) :
    s.card = (∑ i ∈ t, (s ∩ nb c i x).card) + 1 := by
  have he (i : D) : s ∩ nb c i x = (s.erase x).filter (fun y => c x y = i) := by
    ext y
    simp [ne_comm,and_comm,and_assoc]
  have hu : (s.erase x).card = ∑ i ∈ t, ((s.erase x).filter (fun y => c x y = i)).card :=
    card_eq_sum_card_fiberwise fun y hy => ht y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
  simp_rw [he]
  rw [←hu,card_erase_of_mem hx,Nat.sub_add_cancel (card_pos.mpr ⟨x,hx⟩)]

def limit : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1)*limit n + 1

lemma limit_bound (h : Good c) (s : Finset P) (t : Finset D)
    (ht : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x y ∈ t) :
    s.card ≤ limit t.card := by
  rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp
  rw [partition_eq s x hx t (ht x hx)]
  by_cases he : t=∅
  · simp [he,limit]
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have hb (i) (hi : i ∈ t) : (s ∩ nb c i x).card ≤ limit (t.card-1) := by
    rw [←card_erase_of_mem hi]
    exact limit_bound h _ _ fun y hy z hz hyz => mem_erase.mpr
      ⟨avoid h (mem_inter.mp hy).2 (mem_inter.mp hz).2 hyz,
        ht y (mem_inter.mp hy).1 z (mem_inter.mp hz).1 hyz⟩
  refine le_trans (Nat.add_le_add_right (sum_le_sum hb) 1) ?_
  rw [sum_const,smul_eq_mul]
  generalize t.card = n at *
  cases n with
  | zero => omega
  | succ n => exact le_rfl
termination_by t.card
decreasing_by rw [card_erase_of_mem hi]; omega

lemma tight (h : Good c) (s : Finset P) (t : Finset D)
    (ht : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x y ∈ t) (hs : s.card=limit t.card)
    (hx : x ∈ s) (hi : i ∈ t) :
    (s ∩ nb c i x).card=limit (t.card-1) := by
  have he := partition_eq s x hx t (ht x hx)
  have hb (j) (hj : j ∈ t) : (s ∩ nb c j x).card ≤ limit (t.card-1) := by
    rw [←card_erase_of_mem hj]
    exact limit_bound h _ _ fun y hy z hz hyz => mem_erase.mpr
      ⟨avoid h (mem_inter.mp hy).2 (mem_inter.mp hz).2 hyz,
        ht y (mem_inter.mp hy).1 z (mem_inter.mp hz).1 hyz⟩
  refine le_antisymm (hb i hi) ?_
  have hu := sum_le_sum (s:=t.erase i) (fun j hj => hb j (mem_erase.mp hj).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hi] at hu
  rw [←sum_erase_add _ _ hi] at he
  have hp := card_pos.mpr (show t.Nonempty from ⟨i,hi⟩)
  generalize t.card=n at *
  cases n with
  | zero => omega
  | succ n => rw [limit,Nat.succ_mul] at hs; simp only [Nat.add_sub_cancel] at *; omega

lemma degree (h : Good c) (i : D) (x : P) : (nb c i x).card=5 := by
  have h₀ := tight h univ univ (fun _ _ _ _ _ => mem_univ _)
    (by rw [card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]; rfl)
    (mem_univ x) (mem_univ i)
  rw [univ_inter,card_univ,Fintype.card_fin] at h₀
  exact h₀

lemma cross_degree (h : Good c) (hy : y ∈ nb c i x) (hij : i ≠ j) :
    (nb c i x ∩ nb c j y).card=2 := by
  have hc : ((univ : Finset D).erase i).card=2 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have ht := tight h (nb c i x) (univ.erase i)
    (fun _ a _ b n => mem_erase.mpr ⟨avoid h a b n,mem_univ _⟩)
    (by rw [degree h,hc]; rfl) hy (mem_erase.mpr ⟨hij.symm,mem_univ _⟩)
  rw [hc] at ht
  exact ht

end Early.Ramsey.FKR.K16
