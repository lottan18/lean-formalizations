import Early.Ramsey62Search

/-! In an ordered five-point attaching set, two vertices joined in one
color have a common neighbor in the other color on the pentagon, and
one additional such neighbor on each side. In T, position 13 also has
the incidence needed for the last step of Kramer's argument. -/

open Finset
namespace Early.Ramsey.FKR.Code

def Both (t : Bool) (p q r : P) (j : D) :=
  p ≠ r ∧ q ≠ r ∧ table t p r = j ∧ table t q r = j

instance (t : Bool) (p q r : P) (j : D) : Decidable (Both t p q r j) := by
  unfold Both
  infer_instance

def witness (t u : Bool) (m : Layout) (r s : P × P) (j : D) :=
  ((m.map Prod.fst).any fun z =>
    decide (Both t r.1 s.1 z j) && positions.any fun l =>
      decide (l ∉ m.map Prod.fst ∧ Both t r.1 s.1 l j ∧
        (t = true → r.1 = 13 → table t z l = 2))) &&
  positions.any fun k => decide (k ∉ m.map Prod.snd ∧ Both u r.2 s.2 k j)

def geometry (t u : Bool) (m : Layout) :=
  m.all fun r => m.all fun s => if r.1 = s.1 then true else
    let k := table t r.1 s.1
    decide (k = 0 ∨ k = 1) &&
      ([0,1] : List D).all fun j => if k = j then true else witness t u m r s j

set_option maxRecDepth 15000
set_option maxHeartbeats 2000000
lemma geometry_check : ∀ t u, (reduced t u).all (fun m =>
    if m.map Prod.fst = [13,10,2,1,0] then geometry t u m else true) = true := by decide +kernel

variable {c : Host} {i : C} {x y : V} {φ : D ↪ C} {t u : Bool}
    {L : Chart c i x φ t} {R : Chart c i y φ u} {m : Layout}
    {r s : P × P} {j : D}

lemma geo_at (hg : geometry t u m = true) (hr : r ∈ m) (hs : s ∈ m) (hne : r.1 ≠ s.1) :
    (table t r.1 s.1 = 0 ∨ table t r.1 s.1 = 1) ∧
    (∀ j, j = 0 ∨ j = 1 → table t r.1 s.1 ≠ j → witness t u m r s j = true) := by
  have he := List.all_eq_true.mp (List.all_eq_true.mp hg _ hr) _ hs
  rw [if_neg hne] at he
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp he
  refine ⟨of_decide_eq_true h₁,fun j hj hn => ?_⟩
  have hh := List.all_eq_true.mp h₂ j (by simpa using hj)
  rwa [if_neg hn] at hh

lemma hit_iff (hm : Realizes L R m) (p : P) :
    p ∈ m.map Prod.fst ↔ L.v p ∈ A c i x y := by
  rw [A,mem_inter,and_iff_right (L.mem _),R.range,List.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩,ha,hp⟩
    change a = p at hp
    subst a
    exact ⟨b,((hm p b).mp ha).symm⟩
  rintro ⟨b,hb⟩
  exact ⟨(p,b),(hm p b).mpr hb.symm,rfl⟩

lemma hit_image (hm : Realizes L R m) :
    (m.map Prod.fst).toFinset.image L.v = A c i x y := by
  rw [← left_image L]
  congr 1
  ext p
  rw [List.mem_toFinset, hit_iff hm, A, mem_inter,and_iff_right (L.mem _), mem_leftSet]

lemma find_hit (hm : Realizes L R m) {z : V} (hz : z ∈ A c i x y) :
    ∃ r ∈ m, L.v r.1 = z := by
  obtain ⟨p,hp⟩ := (L.range _).mp (mem_inter.mp hz).1
  obtain ⟨q,hq⟩ := (R.range _).mp (mem_inter.mp hz).2
  exact ⟨(p,q),(hm p q).mpr (hp.trans hq.symm),hp⟩

lemma Both.mem {p q z : P} (h : Both t p q z j) (L : Chart c i x φ t) :
    L.v z ∈ A c (φ j) (L.v p) (L.v q) :=
  mem_inter.mpr ⟨mem_N.mpr ⟨L.inj.ne h.1,by rw [L.edge _ _ h.1,h.2.2.1]⟩,
    mem_N.mpr ⟨L.inj.ne h.2.1,by rw [L.edge _ _ h.2.1,h.2.2.2]⟩⟩

lemma witness_spec (hm : Realizes L R m) (hr : r ∈ m) (hs : s ∈ m)
    (hw : witness t u m r s j = true) :
    let B := A c (φ j) (L.v r.1) (L.v s.1)
    3 ≤ B.card ∧
      (t = true → r.1 = 13 → ∃ z ∈ A c i x y, z ∈ B ∧ ∃ w ∈ B, z ≠ w ∧ c z w = φ 2) := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨z,hz,h₃⟩ := List.any_eq_true.mp h₁
  obtain ⟨h₃,h₄⟩ := Bool.and_eq_true_iff.mp h₃
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h₄
  obtain ⟨b,_,hb⟩ := List.any_eq_true.mp h₂
  obtain ⟨na,pa,ea⟩ := of_decide_eq_true ha
  obtain ⟨nb,pb⟩ := of_decide_eq_true hb
  have hz' := Both.mem (of_decide_eq_true h₃) L
  have ha' := Both.mem pa L
  have hb' := Both.mem pb R
  rw [← (hm _ _).mp hr,← (hm _ _).mp hs] at hb'
  have hza : z ≠ a := by rintro rfl; exact na hz
  have hne (p) : L.v p ≠ R.v b := fun e =>
    nb (List.mem_map.mpr ⟨(p,b),(hm _ _).mpr e,rfl⟩)
  exact ⟨two_lt_card.mpr ⟨_,hz',_,ha',_,hb',L.inj.ne hza,hne _,hne _⟩,
    fun ht hf => ⟨_,(hit_iff hm _).mp hz,hz',_,ha',L.inj.ne hza,
      by rw [L.edge z a hza,ea ht hf]⟩⟩

end Early.Ramsey.FKR.Code
