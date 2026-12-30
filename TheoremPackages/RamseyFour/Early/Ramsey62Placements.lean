import Early.Ramsey62Supports

/-! Match equal vertices in the two full neighborhoods. After normalizing
the left subset, put the first matched vertex at position 0 on the right.
Extend the matching one position at a time, checking previous edge colors. -/

open Finset
namespace Early.Ramsey.FKR

abbrev Layout := List (P × P)

def extend (t u : Bool) (p q : P) (m : Layout) : Bool :=
  m.all fun r => decide (q ≠ r.2 ∧ table t p r.1 = table u q r.2)

def matchings (t u : Bool) : List P → Layout → List Layout
  | [], m => [m]
  | p::ps, m => positions.flatMap fun q =>
      if extend t u p q m then matchings t u ps ((p,q)::m) else []

def layouts (t u : Bool) : List Layout :=
  (representatives t).flatMap fun s => matchings t u s.tail [(0,0)]

variable {c : Host} {i : C} {x y : V} {φ : D ↪ C} {t u : Bool}
  {L : Chart c i x φ t} {R : Chart c i y φ u}

def Realizes (L : Chart c i x φ t) (R : Chart c i y φ u) (m : Layout) : Prop :=
  ∀ p q, (p,q) ∈ m ↔ L.v p = R.v q

lemma extend_all (l : List P) (m : Layout) (hl : l.Nodup)
    (he : ∀ p q, (p,q) ∈ m → L.v p = R.v q)
    (hd : ∀ p q, (p,q) ∈ m → p ∉ l)
    (hf : ∀ p, p ∈ leftSet L y ↔ p ∈ l ∨ ∃ q, (p,q) ∈ m) :
    ∃ m' ∈ matchings t u l m, Realizes L R m' := by
  induction l generalizing m with
  | nil =>
    refine ⟨m,by simp [matchings],fun p q => ⟨he p q,?_⟩⟩
    intro h
    have hp : p ∈ leftSet L y := (mem_leftSet _ _).mpr
      ((R.range _).mpr ⟨q,h.symm⟩)
    obtain ⟨z,hz⟩ := ((hf p).mp hp).resolve_left (by simp)
    rw [← R.inj ((he p z hz).symm.trans h)]
    exact hz
  | cons p ps ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hl
    have hp := (hf p).mpr (.inl (by simp))
    obtain ⟨q,hq⟩ := (R.range _).mp ((mem_leftSet _ _).mp hp)
    have hx : extend t u p q m = true := by
      apply List.all_eq_true.mpr
      rintro ⟨a,b⟩ hab
      have hne : p ≠ a := by
        rintro rfl
        exact hd _ _ hab (by simp)
      have hnq : q ≠ b := by
        rintro rfl
        exact hne (L.inj (hq.symm.trans (he _ _ hab).symm))
      apply decide_eq_true
      refine ⟨hnq,φ.injective ?_⟩
      rw [← L.edge p a hne,← R.edge q b hnq,hq,he _ _ hab]
    have he' (a b) (hab : (a,b) ∈ (p,q)::m) : L.v a = R.v b := by
      rcases List.mem_cons.mp hab with h|h
      · cases h; exact hq.symm
      exact he _ _ h
    have hd' (a b) (hab : (a,b) ∈ (p,q)::m) : a ∉ ps := by
      rcases List.mem_cons.mp hab with h|h
      · cases h; exact hn
      exact fun ha => hd _ _ h (List.mem_cons_of_mem _ ha)
    have hf' (a) : a ∈ leftSet L y ↔ a ∈ ps ∨ ∃ b, (a,b) ∈ (p,q)::m := by
      rw [hf]
      simp [exists_or,or_assoc,or_left_comm]
    obtain ⟨m',hm',hr⟩ := ih _ hl he' hd' hf'
    refine ⟨m',List.mem_flatMap.mpr ⟨q,all_positions _,?_⟩,hr⟩
    rw [if_pos hx]
    exact hm'

lemma representatives_head {s : List P} (hs : s ∈ representatives t) :
    s = 0::s.tail ∧ s.Nodup := by
  have : ∀ t, (representatives t).all (fun l => decide (l = 0::l.tail ∧ l.Nodup)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (this t) s hs)

lemma normalized_match (L : Chart c i x φ t) (R : Chart c i y φ u)
    (h : Eligible t (leftSet L y)) :
    ∃ (ψ : D ↪ C) (L' : Chart c i x ψ t) (R' : Chart c i y ψ u),
      ∃ m ∈ layouts t u, Realizes L' R' m := by
  obtain ⟨s,hs,e,z,r,hm⟩ := Bits.cover _ _ h
  let F := L.change (act_ok t e z r)
  have hd (p) : p ∈ leftSet F y ↔ p ∈ s := by
    rw [mem_leftSet]
    change L.v (act t e z r p) ∈ N c i y ↔ _
    rw [← mem_leftSet]
    rw [hm,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨q,hq,he⟩
      rw [← (act_ok t e z r).2.1 q p he]
      exact hq
    exact fun hp => ⟨p,hp,rfl⟩
  obtain ⟨hhead,hnd⟩ := representatives_head hs
  have hzero : (0:P) ∈ leftSet F y := (hd _).mpr (by rw [hhead]; simp)
  obtain ⟨q,hq⟩ := (R.range _).mp ((mem_leftSet _ _).mp hzero)
  let G := R.change (move_ok u e q).1
  have he : F.v 0 = G.v 0 := by
    change F.v 0 = R.v (move u e q 0)
    rw [(move_ok _ _ _).2,hq]
  rw [hhead] at hnd
  obtain ⟨hn,hnd⟩ := List.nodup_cons.mp hnd
  have hf (p) : p ∈ leftSet F y ↔ p ∈ s.tail ∨ ∃ r : P, (p,r) ∈ [(0,0)] := by
    rw [hd]
    conv => lhs; rw [hhead]
    simp [or_comm]
  obtain ⟨m,hm,hr⟩ := extend_all (L:=F) (R:=G) s.tail [(0,0)] hnd
    (by intro a b hab; simp at hab; rw [hab.1,hab.2]; exact he)
    (by intro a b hab; simp at hab; rw [hab.1]; exact hn) hf
  exact ⟨_,F,G,m,List.mem_flatMap.mpr ⟨s,hs,hm⟩,hr⟩

end Early.Ramsey.FKR
