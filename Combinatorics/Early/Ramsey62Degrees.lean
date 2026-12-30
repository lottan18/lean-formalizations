import Early.Ramsey62Basic
import Mathlib.Algebra.Group.Action.Defs

/-! Fettes–Kramer–Radziszowski, §3. Degree bounds and the existence of
two full neighborhoods whose intersection has order between 3 and 14. -/

open Finset
namespace Early.Ramsey.FKR

variable {c : Host} {i j : C} {x y z : V}

lemma Good.flip (h : Good c) (hy : y ∈ N c i x) : x ∈ N c i y := by
  obtain ⟨hne,he⟩ := mem_N.mp hy
  exact mem_N.mpr ⟨hne.symm,(h.symm _ _).trans he⟩

lemma Good.avoid (h : Good c) (hy : y ∈ N c i x) (hz : z ∈ N c i x)
    (hne : y ≠ z) : c y z ≠ i := by
  obtain ⟨hxy,e⟩ := mem_N.mp hy
  obtain ⟨hxz,f⟩ := mem_N.mp hz
  exact fun g => h.mono hxy hxz hne (e.trans f.symm) (e.trans g.symm)

lemma Good.disjoint (h : Good c) (hxy : y ∈ N c i x) :
    Disjoint (N c i x) (N c i y) :=
  disjoint_left.mpr fun _ hz hzy => h.avoid hxy hz (mem_N.mp hzy).1 (mem_N.mp hzy).2

lemma card_decompose (s : Finset V) (x : V) (hx : x ∈ s) (t : Finset C)
    (h : ∀ y ∈ s, x ≠ y → c x y ∈ t) :
    s.card = (∑ i ∈ t, (s ∩ N c i x).card) + 1 := by
  have eq (i : C) : s ∩ N c i x = (s.erase x).filter (fun y => c x y = i) := by
    ext z
    simp [ne_comm, and_comm, and_assoc]
  have he : (s.erase x).card = ∑ i ∈ t, ((s.erase x).filter (fun y => c x y = i)).card :=
    card_eq_sum_card_fiberwise (fun y hy => h y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm)
  simp_rw [eq]
  rw [← he,card_erase_of_mem hx,Nat.sub_add_cancel (card_pos.mpr ⟨x,hx⟩)]

def upper : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1)*upper n + 1

lemma Good.card_bound (h : Good c) (s : Finset V) (t : Finset C)
    (ht : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x y ∈ t) :
    s.card ≤ upper t.card := by
  rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp
  rw [card_decompose s x hx t (ht x hx)]
  by_cases he : t = ∅
  · simp [he,upper]
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have hb (i) (hi : i ∈ t) : (s ∩ N c i x).card ≤ upper (t.card - 1) := by
    rw [← card_erase_of_mem hi]
    exact h.card_bound _ _ fun y hy z hz hyz => mem_erase.mpr
      ⟨h.avoid (mem_inter.mp hy).2 (mem_inter.mp hz).2 hyz,
        ht y (mem_inter.mp hy).1 z (mem_inter.mp hz).1 hyz⟩
  refine le_trans (Nat.add_le_add_right (sum_le_sum hb) 1) ?_
  rw [sum_const,smul_eq_mul]
  generalize t.card = n at *
  cases n with
  | zero => omega
  | succ n => exact le_rfl
termination_by t.card
decreasing_by rw [card_erase_of_mem hi]; omega

lemma Good.deg_le (h : Good c) (i : C) (x : V) : deg c i x ≤ 16 := by
  have := h.card_bound (N c i x) (univ.erase i)
    (fun _ hy _ hz e => mem_erase.mpr ⟨h.avoid hy hz e,mem_univ _⟩)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at this
  exact this

lemma Good.cross (h : Good c) (x y : V) (hne : i ≠ j) :
    (N c i x ∩ N c j y).card ≤ 5 := by
  have := h.card_bound (N c i x ∩ N c j y) ((univ.erase i).erase j)
    fun _ ha _ hb e => mem_erase.mpr
      ⟨h.avoid (mem_inter.mp ha).2 (mem_inter.mp hb).2 e,mem_erase.mpr
        ⟨h.avoid (mem_inter.mp ha).1 (mem_inter.mp hb).1 e,mem_univ _⟩⟩
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at this
  exact this

lemma deg_sum (c : Host) (x : V) : ∑ i, deg c i x = 61 := by
  have ht := card_decompose (c:=c) univ x (mem_univ _) univ (fun _ _ _ => mem_univ _)
  simp only [univ_inter,card_univ,Fintype.card_fin] at ht
  unfold deg
  omega

lemma Good.lower (h : Good c) (i : C) (x : V) : 13 ≤ deg c i x := by
  have hb := sum_le_sum (s:=univ.erase i) (fun j _ => h.deg_le j x)
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hb
  have hs := sum_erase_add _ (fun j => deg c j x) (mem_univ i)
  rw [deg_sum] at hs
  omega

lemma Good.full (h : Good c) (x : V) : ∃ i, deg c i x = 16 := by
  by_contra! h'
  have hb := sum_le_sum (s:=univ) (fun j _ => Nat.le_of_lt_succ
    (lt_of_le_of_ne (h.deg_le j x) (h' j)))
  rw [deg_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hb
  omega

lemma deg_spread (h : Good c) (hxy : y ∈ N c i x) (hne : i ≠ j) :
    deg c i x ≤ (N c i x ∩ N c j y).card + 11 := by
  let s := (univ.erase i).erase j
  have hs : s.card = 2 := by
    unfold s
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have hb := sum_le_sum (s:=s)
    (fun k hk => h.cross x y (mem_erase.mp (mem_erase.mp hk).2).1.symm)
  rw [sum_const,smul_eq_mul,hs] at hb
  have hd := card_decompose (c:=c) (N c i x) y hxy (univ.erase i)
    fun _ hz hn => mem_erase.mpr ⟨h.avoid hxy hz hn,mem_univ _⟩
  rw [← sum_erase_add _ _ (mem_erase.mpr ⟨hne.symm,mem_univ _⟩)] at hd
  unfold deg
  dsimp [s] at hb
  omega

lemma Good.cross_eq (h : Good c) (hf : deg c i x = 16) (hy : y ∈ N c i x)
    (hne : i ≠ j) : (N c i x ∩ N c j y).card = 5 := by
  have := deg_spread h hy hne
  have := h.cross x y hne
  omega

lemma Good.overlap_le (h : Good c) (hxy : x ≠ y) :
    (A c i x y).card ≤ 14 := by
  let j := c x y
  have hy : y ∈ N c j x := mem_N.mpr ⟨hxy,rfl⟩
  by_cases he : j = i
  · subst i
    rw [A,disjoint_iff_inter_eq_empty.mp (h.disjoint hy)]
    simp
  have h₁ := deg_spread h hy he
  have h₂ := h.lower j x
  have hd : Disjoint (A c i x y) (N c j x ∩ N c i y) := by
    refine disjoint_left.mpr fun z hz hz' => he ?_
    exact (mem_N.mp (mem_inter.mp hz').1).2.symm.trans (mem_N.mp (mem_inter.mp hz).1).2
  have hb := card_le_card (show A c i x y ∪ (N c j x ∩ N c i y) ⊆ N c i y from
    union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint hd] at hb
  have ht := h.deg_le i y
  unfold deg at ht
  omega

lemma card_union_lower {f : V → Finset V} (s : Finset V)
    (hf : ∀ x ∈ s, (f x).card = 16)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (f x ∩ f y).card ≤ 2) :
    16*s.card ≤ (s.biUnion f).card + s.card*(s.card-1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have inc : s ⊆ insert x s := subset_insert _ _
    have hi := ih (fun z hz => hf _ (inc hz)) fun y hy z hz => hs _ (inc hy) _ (inc hz)
    have hi' : (f x ∩ s.biUnion f).card ≤ s.card*2 := by
      rw [inter_biUnion]
      refine le_trans card_biUnion_le ?_
      have hb := sum_le_sum (s:=s) fun y hy => hs x (mem_insert_self x s) y (inc hy)
        (by rintro rfl; exact hx hy)
      rwa [sum_const,smul_eq_mul] at hb
    have hi'' := card_union_add_card_inter (f x) (s.biUnion f)
    rw [hf x (mem_insert_self x s)] at hi''
    rw [card_insert_of_notMem hx,biUnion_insert,Nat.add_sub_cancel]
    rw [Nat.mul_sub, Nat.mul_one] at hi
    rw [Nat.add_mul, Nat.one_mul]
    have hs2 : s.card ≤ s.card * s.card := by
      rcases Nat.eq_zero_or_pos s.card with h|h
      · simp [h]
      exact Nat.le_mul_of_pos_right s.card h
    omega

lemma Good.large_overlap (h : Good c) :
    ∃ (i : C) (x y : V), x ≠ y ∧ deg c i x = 16 ∧ deg c i y = 16 ∧
      3 ≤ (A c i x y).card := by
  choose f hf using h.full
  have he : ∃ i, 16 ≤ (univ.filter fun x => f x = i).card := by
    by_contra! hn
    have hc : (univ : Finset V).card = ∑ i, (univ.filter fun x => f x = i).card :=
      card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    have hb := sum_le_sum (s:=univ) fun i _ => Nat.le_of_lt_succ (hn i)
    rw [← hc,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,card_univ,Fintype.card_fin] at hb
    omega
  obtain ⟨i,hi⟩ := he
  obtain ⟨s,hs,he⟩ := exists_subset_card_eq (show 6 ≤ (univ.filter fun x => f x = i).card by omega)
  have hg (x) (hx : x ∈ s) : deg c i x = 16 := by
    rw [← (mem_filter.mp (hs hx)).2]
    exact hf x
  by_contra! hn
  have hu := card_union_lower (f:=N c i) s hg fun x hx y hy hxy =>
    Nat.le_of_lt_succ (hn i x y hxy (hg x hx) (hg y hy))
  have hv := (s.biUnion (N c i)).card_le_univ
  rw [Fintype.card_fin] at hv
  rw [he] at hu
  omega

end Early.Ramsey.FKR
