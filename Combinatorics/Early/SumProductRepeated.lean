import Early.SumProductOrbit
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-! Corollary 3.6(i),(ii). We use extended cardinality to distinguish
the exceptional zero fiber, which can have infinitely many pairs. -/
open scoped Pointwise
namespace Early.SumProduct

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x y z w R : K} {r : ℚ} {a b c d e f g h : ℤ}

def reps (x y R z : K) := {p : K×K | p.1 ∈ orbit x R ∧ p.2 ∈ orbit y R ∧ p.1+p.2=z}

def repeated (x y R : K) := {z : K | 1 < (reps x y R z).encard}

def SingleOrbit (R : K) (s : Set K) := s=∅ ∨ ∃ z ≠ 0, s=orbit z R

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem rep_iff {p : K×K} : p ∈ reps x y R z ↔
    ∃ a b : ℤ, p=(x*R^a,y*R^b) ∧ x*R^a+y*R^b=z := by
  rcases p with ⟨u,v⟩
  constructor
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩,he⟩
    exact ⟨i,j,Prod.ext hi hj,by rw [←hi,←hj]; exact he⟩
  · rintro ⟨i,j,h,he⟩
    rw [h]
    exact ⟨⟨i,rfl⟩,⟨j,rfl⟩,he⟩

theorem rep_repeat (hr : 1 < |R|) (hx : x ≠ 0) : z ∈ repeated x y R ↔
    ∃ a b c d : ℤ, a<b ∧ x*R^b+y*R^c=z ∧ x*R^a+y*R^d=z := by
  change 1 < (reps x y R z).encard ↔ _
  rw [←not_le,Set.encard_le_one_iff_subsingleton,Set.not_subsingleton_iff]
  constructor
  · rintro ⟨p,hp,q,hq,hpq⟩
    obtain ⟨a,d,rfl,h₁⟩ := rep_iff.mp hp
    obtain ⟨b,c,rfl,h₂⟩ := rep_iff.mp hq
    rcases lt_trichotomy a b with h|h|h
    · exact ⟨a,b,c,d,h,h₂,h₁⟩
    · subst b
      exact (hpq (Prod.ext rfl (add_left_cancel (h₁.trans h₂.symm)))).elim
    · exact ⟨b,a,d,c,h,h₁,h₂⟩
  · rintro ⟨a,b,c,d,hab,hb,ha⟩
    exact ⟨(x*R^a,y*R^d),rep_iff.mpr ⟨a,d,rfl,ha⟩,
      (x*R^b,y*R^c),rep_iff.mpr ⟨b,c,rfl,hb⟩,fun he =>
        hab.ne (signed_identity hr hx (congrArg Prod.fst he))⟩

theorem corollary_3_6_i (hr : 1 < |r|) (hn : r≠ -2)
    (hx : x ≠ 0) (hs : orbit x (r:K) ≠ orbit y (r:K)) (hz : z ≠ 0) :
    (reps x y (r:K) z).encard ≤ 2 := by
  have ht := signed_cast (K:=K) hr
  have hu : y ∉ orbit x (r:K) := fun he => hs (orbit_eq (signed_ne ht) he).symm
  by_cases h : z ∈ repeated x y (r:K)
  · obtain ⟨a,b,c,d,hab,hb,ha⟩ := (rep_repeat ht hx).mp h
    let p := (x*(r:K)^a,y*(r:K)^d)
    let q := (x*(r:K)^b,y*(r:K)^c)
    have hpq : p ≠ q := fun he => hab.ne (signed_identity ht hx (congrArg Prod.fst he))
    have hsub : reps x y (r:K) z ⊆ {p,q} := by
      intro s hs'
      obtain ⟨e,f,rfl,he⟩ := rep_iff.mp hs'
      have h₁ := hb.trans ha.symm
      have h₂ : x*(r:K)^b+y*(r:K)^c ≠ 0 := hb ▸ hz
      have h₃ : e=a ∨ e=b := by
        rcases lt_or_ge e b with heb|heb
        · have h₄ := parallel_iii hr hn hx hu hab heb h₁ (hb.trans he.symm) h₂
          unfold Parallel at h₄
          omega
        · have h₄ := parallel_iii hr hn hx hu hab (hab.trans_le heb) h₁ (he.trans ha.symm) h₂
          unfold Parallel at h₄
          omega
      rcases h₃ with rfl|rfl
      · exact Or.inl (Prod.ext rfl (add_left_cancel (he.trans ha.symm)))
      · exact Or.inr (Prod.ext rfl (add_left_cancel (he.trans hb.symm)))
    exact (Set.encard_le_encard hsub).trans (Set.encard_pair hpq).le
  · exact (not_lt.mp h).trans (by decide)

theorem corollary_3_6_ii (hr : 1 < |r|) (hn : r≠ -2) (hx : x ≠ 0)
    (hs : orbit x (r:K) ≠ orbit y (r:K)) :
    SingleOrbit (r:K) (repeated x y (r:K)) ∨ repeated x y (r:K) = {0} := by
  have ht := signed_cast (K:=K) hr
  have h₀ := signed_ne ht
  have hu : y ∉ orbit x (r:K) := fun he => hs (orbit_eq h₀ he).symm
  by_cases h : ∃ z ∈ repeated x y (r:K), z ≠ 0
  · obtain ⟨z,hz,hne⟩ := h
    obtain ⟨a,b,c,d,hab,hb,ha⟩ := (rep_repeat ht hx).mp hz
    refine Or.inl (Or.inr ⟨z,hne,?_⟩)
    ext w
    rw [rep_repeat ht hx]
    constructor
    · rintro ⟨e,f,g,h,hef,hf,he⟩
      have hp := parallel_iii hr hn hx hu hab hef (hb.trans ha.symm)
        (hf.trans he.symm) (hb ▸ hne)
      exact ⟨e-a,move_sum h₀ ha he hp.2.2⟩
    · rintro ⟨i,rfl⟩
      refine ⟨a+i,b+i,c+i,d+i,by omega,?_,?_⟩
      · rw [←hb,add_mul,zpow_add₀ h₀,zpow_add₀ h₀,mul_assoc,mul_assoc y]
      · rw [←ha,add_mul,zpow_add₀ h₀,zpow_add₀ h₀,mul_assoc,mul_assoc y]
  · push Not at h
    by_cases hz : 0 ∈ repeated x y (r:K)
    · exact Or.inr (Set.eq_singleton_iff_unique_mem.mpr ⟨hz,h⟩)
    · exact Or.inl (Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun z he => hz (h z he ▸ he)))

end Early.SumProduct
