import Early.CoverTableRows

/-! Table 1, k = 5, 6, 7. We transport the orbit representatives
produced by the search to the representatives printed in the paper.
For these small rows only eight affine maps are needed. -/
open Finset
namespace Early.Cover.Table

def printed5 : List Code :=
  [[(1,2),(1,3),(2,4),(2,6),(0,12)]]

def printed6 : List Code :=
  [[(1,2),(1,3),(2,4),(2,6),(4,8),(0,24)],
   [(1,2),(1,3),(2,4),(4,8),(8,12),(0,24)],
   [(1,2),(1,3),(2,6),(4,8),(6,12),(0,24)]]

def printed7 : List Code :=
  [[(1,2),(1,3),(2,4),(2,6),(4,8),(8,16),(0,48)],
   [(1,2),(1,3),(2,4),(2,6),(3,9),(6,18),(0,36)],
   [(1,2),(1,3),(2,4),(2,6),(6,9),(12,18),(0,36)],
   [(1,2),(1,3),(2,4),(2,6),(8,16),(12,24),(0,48)],
   [(1,2),(1,3),(2,4),(4,8),(8,12),(8,16),(0,48)],
   [(1,2),(1,3),(2,4),(4,8),(8,16),(8,24),(0,48)],
   [(1,2),(1,3),(2,4),(3,9),(8,12),(6,18),(0,36)],
   [(1,2),(1,3),(2,4),(6,9),(8,12),(12,18),(0,36)],
   [(1,2),(1,3),(2,4),(8,12),(8,16),(12,24),(0,48)],
   [(1,2),(1,3),(2,6),(4,8),(6,12),(8,16),(0,48)],
   [(1,2),(1,3),(2,6),(3,9),(6,12),(6,18),(0,36)],
   [(1,2),(1,3),(2,6),(6,9),(6,12),(12,18),(0,36)],
   [(1,2),(1,3),(2,6),(6,12),(8,16),(12,24),(0,48)],
   [(1,2),(2,4),(2,6),(3,9),(4,12),(6,18),(0,36)],
   [(1,2),(2,4),(2,6),(6,9),(4,12),(12,18),(0,36)]]

def moves : List (ℤ × ℤ × ℤ) :=
  [(5,29,33),(5,29,21),(1,1,1),(1,1,13),(5,29,25),(5,29,1),(1,1,37),(1,1,19)]

def raw (k : ℕ) := (combine k (candidates k)).flatten

def Agrees (k : ℕ) (P : List Code) :=
  P.Nodup ∧ P.length = (raw k).length ∧
    ∀ C ∈ raw k, ∃ D ∈ P, support C = support D ∧
      ∃ q ∈ moves, q.2.1*q.1 ≡ 1 [ZMOD (period C.toFinset:ℤ)] ∧
        affine q.1 q.2.2 C.toFinset = D.toFinset

def Represents (k : ℕ) (L : List Code) :=
  L.Nodup ∧ (∀ C ∈ L, Member k C.toFinset ∧ Primitive k C.toFinset) ∧
    ∀ S, Member k S → Primitive k S → ∃! C, C ∈ L ∧ Equivalent S C.toFinset

variable {k : ℕ} {P : List Code}

theorem raw_census (hl : 5 ≤ k) (hk : k ≤ 10) :
    Census (fun C => Member k C.toFinset ∧ Primitive k C.toFinset)
      (combine k (candidates k)) := by
  have hs : (candidates k).Nodup ∧ ∀ n ∈ candidates k, 0 < n := by
    interval_cases k <;> decide +kernel
  exact (combine_sound k hs.1 hs.2).mono fun _ h => ⟨h.1,h.2.1⟩

theorem raw_correct (hl : 5 ≤ k) (hk : k ≤ 10) : Represents k (raw k) := by
  have h := raw_census hl hk
  have ht (C : Code) (hc : C ∈ raw k) : Member k C.toFinset ∧ Primitive k C.toFinset := by
    obtain ⟨g,hg,hc'⟩ := List.mem_flatten.mp hc
    exact h.correct g hg C hc'
  have hv (C : Code) (hc : C ∈ raw k) := (ht C hc).1.1
  refine ⟨h.no_repeats.imp_of_mem (fun hc _ hn he => hn (he ▸ Equivalent.refl (hv _ hc))),ht,?_⟩
  intro S hS hp
  obtain ⟨C,hC,he⟩ := table_complete hS rfl ((primitive_iff_odd hS hk).mp hp)
  obtain ⟨g,hg,hC⟩ := List.mem_flatten.mp hC
  have hh : C ∈ raw k := List.mem_flatten.mpr
    ⟨g,List.mem_flatMap_of_mem (period_candidate hS hk hp) hg,hC⟩
  refine ⟨C,⟨hh,he⟩,?_⟩
  rintro D ⟨hd,hd'⟩
  have hu : ∀ ⦃X⦄, X ∈ raw k → ∀ ⦃Y⦄, Y ∈ raw k →
      Equivalent X.toFinset Y.toFinset → X = Y :=
    List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => rfl)
      (h.no_repeats.imp fun hn h => (hn h).elim)
      (h.no_repeats.imp_of_mem fun _ hy hn h => (hn (Equivalent.symm (hv _ hy) h)).elim)
  exact hu hd hh (Equivalent.trans (hv D hd) (Equivalent.symm hS.1 hd') he)

theorem Agrees.represents (ha : Agrees k P) (hl : 5 ≤ k) (hk : k ≤ 10) :
    Represents k P := by
  classical
  obtain ⟨hn,hv,hu⟩ := raw_correct hl hk
  obtain ⟨hp,hk',he⟩ := ha
  have hmap : ∀ C ∈ raw k, ∃ D ∈ P, Equivalent C.toFinset D.toFinset := by
    intro C hc
    obtain ⟨D,hd,_,⟨a,b,n⟩,_,h₁,h₂⟩ := he C hc
    exact ⟨D,hd,a,b,n,h₁,h₂⟩
  choose! f hf hg using hmap
  have hi : Set.InjOn f (raw k).toFinset := by
    intro C hc D hd he
    have hc' := List.mem_toFinset.mp hc
    have hd' := List.mem_toFinset.mp hd
    obtain ⟨hm,hp⟩ := hv C hc'
    have hd'' := hg D hd'
    rw [←he] at hd''
    have hh := Equivalent.trans hm.1 (hg C hc') (Equivalent.symm (hv D hd').1.1 hd'')
    exact (hu _ hm hp).unique ⟨hc',Equivalent.refl hm.1⟩ ⟨hd',hh⟩
  have hs : (raw k).toFinset.image f = P.toFinset := by
    apply eq_of_subset_of_card_le
    · intro D hD
      obtain ⟨C,hc,rfl⟩ := mem_image.mp hD
      exact List.mem_toFinset.mpr (hf C (List.mem_toFinset.mp hc))
    · rw [card_image_of_injOn hi,List.toFinset_card_of_nodup hp,
        List.toFinset_card_of_nodup hn,hk']
  have hs' (D : Code) (hd : D ∈ P) : ∃ C ∈ raw k, f C = D := by
    have ht := List.mem_toFinset.mpr hd
    rw [←hs] at ht
    simpa using mem_image.mp ht
  refine ⟨hp,?_,?_⟩
  · intro D hd
    obtain ⟨C,hc,rfl⟩ := hs' D hd
    obtain ⟨hm,hp⟩ := hv C hc
    have h := hg C hc
    refine ⟨hm.transport h,primitive_of_odd ?_⟩
    obtain ⟨c,hc',ho⟩ := (primitive_iff_odd hm hk).mp hp
    have ht : c.2 ∈ (f C).toFinset.image Prod.snd := by
      rw [←h.support]; exact mem_image_of_mem _ hc'
    obtain ⟨d,hd',he'⟩ := mem_image.mp ht
    exact ⟨d,hd',he'.symm ▸ ho⟩
  · intro S hS hp
    obtain ⟨C,⟨hc,he⟩,huniq⟩ := hu S hS hp
    refine ⟨f C,⟨hf C hc,Equivalent.trans hS.1 he (hg C hc)⟩,?_⟩
    rintro D ⟨hd,ht⟩
    obtain ⟨E,he',rfl⟩ := hs' D hd
    exact congrArg f (huniq E ⟨he',Equivalent.trans hS.1 ht
      (Equivalent.symm (hv E he').1.1 (hg E he'))⟩)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem printed_5 : Represents 5 printed5 := by
  apply Agrees.represents _ (by decide) (by decide)
  unfold Agrees
  decide +kernel

theorem printed_6 : Represents 6 printed6 := by
  apply Agrees.represents _ (by decide) (by decide)
  unfold Agrees
  decide +kernel

theorem printed_7 : Represents 7 printed7 := by
  apply Agrees.represents _ (by decide) (by decide)
  unfold Agrees
  decide +kernel

end Early.Cover.Table
