import Early.Ramsey62Geometry
import Early.Ramsey62Sound

/-! Translation of the surviving five-point matchings to the geometric
properties needed in the global argument. -/

open Finset
namespace Early.Ramsey.FKR.Code

variable {c : Host} {i : C} {x y : V} {φ : D ↪ C} {t u : Bool}
    {L : Chart c i x φ t} {R : Chart c i y φ u} {m : Layout}

lemma palette_ok (L : Chart c i x φ t) : Palette (φ 0) (φ 1) (φ 2) i :=
  ⟨φ.injective.ne (by decide),φ.injective.ne (by decide),L.colors 0,
   φ.injective.ne (by decide),L.colors 1,L.colors 2⟩

lemma geometry_of_survives (h : survives t u m = true) (hr : m ∈ reduced t u) :
    geometry t u m = true := by
  have he := List.all_eq_true.mp (geometry_check t u) _ hr
  rwa [if_pos (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)] at he

lemma two_hues {j : C} (h : j = φ 0 ∨ j = φ 1) :
    ∃ k : D, (k = 0 ∨ k = 1) ∧ φ k = j := by
  rcases h with rfl|rfl
  · exact ⟨_,.inl rfl,rfl⟩
  exact ⟨_,.inr rfl,rfl⟩

theorem shape_survives (h : Good c) (hc : Catalog c) (hm : Realizes L R m)
    (hr : m ∈ reduced t u) (hs : survives t u m = true) :
    Shape c i x y (φ 0) (φ 1) (φ 2) := by
  have hp := of_decide_eq_true (Bool.and_eq_true_iff.mp hs).1
  have hg := geometry_of_survives hs hr
  refine ⟨palette_ok L,?_,?_,?_,?_,?_⟩
  · rw [← hit_image hm,card_image_of_injective _ L.inj,hp]
    decide
  · intro v hv w hw hne
    obtain ⟨a,ha,rfl⟩ := find_hit hm hv
    obtain ⟨b,hb,rfl⟩ := find_hit hm hw
    have ne : a.1 ≠ b.1 := fun e => hne (congrArg L.v e)
    rw [L.edge _ _ ne]
    exact (geo_at hg ha hb ne).1.imp (congrArg φ) (congrArg φ)
  · intro v hv
    obtain ⟨⟨p,q⟩,ha,rfl⟩ := find_hit hm hv
    exact low_missing h hc hm hs ha
  · intro j hj v hv w hw hne he
    obtain ⟨k,hk,rfl⟩ := two_hues hj
    obtain ⟨a,ha,rfl⟩ := find_hit hm hv
    obtain ⟨b,hb,rfl⟩ := find_hit hm hw
    have ne : a.1 ≠ b.1 := fun e => hne (congrArg L.v e)
    have hn : table t a.1 b.1 ≠ k := fun e => he ((L.edge _ _ ne).trans (congrArg φ e))
    have hu := (geo_at hg ha hb ne).2 k hk hn
    exact ⟨(witness_spec hm ha hb hu).1,twisted_remaining h hc hm hs ha hk⟩
  · intro ht
    have h13 : (13:P) ∈ m.map Prod.fst := by rw [hp]; decide
    obtain ⟨a,ha,ha₁⟩ := List.mem_map.mp h13
    refine ⟨L.v a.1,(hit_iff hm _).mp (ha₁.symm ▸ h13),?_⟩
    intro j hj v hv hne he
    obtain ⟨k,hk,rfl⟩ := two_hues hj
    obtain ⟨b,hb,rfl⟩ := find_hit hm hv
    have ne : a.1 ≠ b.1 := fun e => hne (congrArg L.v e)
    have hn : table t a.1 b.1 ≠ k := fun e => he ((L.edge _ _ ne).trans (congrArg φ e))
    exact (witness_spec hm ha hb ((geo_at hg ha hb ne).2 k hk hn)).2
      (L.twist.mpr ht) ha₁

end Early.Ramsey.FKR.Code
