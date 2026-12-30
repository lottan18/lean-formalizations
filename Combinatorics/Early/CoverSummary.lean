import Early.CoverStatsSmall
import Early.CoverStats144K9
import Early.CoverStats192K9
import Early.CoverStats120K10
import Early.CoverStats144K10
import Early.CoverStats192K10
import Early.CoverStats216K10
import Early.CoverStats288K10
import Early.CoverStats384K10
import Early.CoverTable
import Early.CoverSupports

/-! Exact multiplicities and largest moduli for Table 1.
The values for k = 9 agree with the printed sets. For k = 10
neither 8 nor 18 occurs as a multiplicity, and 80 and 192 do not
occur as largest moduli. -/
open Finset
namespace Early.Cover.Table

def AtSupport (k : ℕ) (X : Finset ℕ) :=
  (raw k).filter (fun C => support C == X)

def Multiplicity (k n : ℕ) := ∃ X, Supports k X ∧ (AtSupport k X).length = n

def Largest (k n : ℕ) := ∃ S, Member k S ∧ Primitive k S ∧ S.sup Prod.snd = n

variable {gs : List (List Code)} {R : Code → Prop} {g : List Code} {C : Code}
  {M k n : ℕ} {ms : List ℕ} {a b : Data}

theorem Census.filter_support (h : Census R gs) (hg : g ∈ gs) (hc : C ∈ g) :
    gs.flatten.filter (fun D => support D == support C) = g := by
  induction gs with
  | nil => simp at hg
  | cons f gs ih =>
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp h.distinct
    rw [List.flatten_cons,List.filter_append]
    rcases List.mem_cons.mp hg with rfl|hg
    · have hf := List.filter_eq_self.mpr (fun D (hd' : D ∈ g) =>
        beq_iff_eq.mpr (h.constant _ (List.mem_cons_self ..) D hd' C hc))
      have he : gs.flatten.filter (fun D => support D == support C) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro D ht'
        obtain ⟨j,hj,he'⟩ := List.mem_flatten.mp ht'
        exact fun h => hd _ hj C hc D he' (beq_iff_eq.mp h).symm
      rw [hf,he,List.append_nil]
    · have hs : Census R gs := ⟨fun _ hh => h.nonempty _ (List.mem_cons_of_mem _ hh),
        fun _ hh => h.correct _ (List.mem_cons_of_mem _ hh),
        fun _ hh => h.constant _ (List.mem_cons_of_mem _ hh),
        fun _ hh => h.inequivalent _ (List.mem_cons_of_mem _ hh),ht⟩
      have hf : f.filter (fun D => support D == support C) = [] :=
        List.filter_eq_nil_iff.mpr (fun D hd' he => hd g hg D hd' C hc (beq_iff_eq.mp he))
      rw [hf,List.nil_append,ih hs hg]

theorem Census.top_eq (h : Census R gs) (hg : g ∈ gs) (hc : C ∈ g) :
    top g = maximum C := by
  cases g with
  | nil => simp at hc
  | cons d g => exact support_maximum (h.constant _ hg d (List.mem_cons_self ..) C hc)

theorem multiplicity_iff (hl : 5 ≤ k) (hk : k ≤ 10) :
    Multiplicity k n ↔ n ∈ (combine k (candidates k)).map List.length := by
  have h := raw_census hl hk
  constructor
  · rintro ⟨X,hx,he⟩
    obtain ⟨D,hd,rfl⟩ := List.mem_map.mp ((raw_supports hl hk X).mp hx)
    obtain ⟨g,hg,hD⟩ := List.mem_flatten.mp hd
    rw [AtSupport,raw,h.filter_support hg hD] at he
    exact List.mem_map.mpr ⟨g,hg,he⟩
  · intro hn
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hn
    obtain ⟨D,hd⟩ := List.exists_mem_of_ne_nil g (h.nonempty g hg)
    obtain ⟨hv,hp⟩ := h.correct g hg D hd
    exact ⟨support D,⟨D.toFinset,hv,hp,rfl⟩,congrArg List.length (h.filter_support hg hd)⟩

theorem largest_iff (hl : 5 ≤ k) (hk : k ≤ 10) :
    Largest k n ↔ n ∈ (combine k (candidates k)).map top := by
  have h := raw_census hl hk
  constructor
  · rintro ⟨S,hs,hp,rfl⟩
    obtain ⟨D,⟨hd,he⟩,_⟩ := (raw_correct hl hk).2.2 S hs hp
    obtain ⟨g,hg,hD⟩ := List.mem_flatten.mp hd
    refine List.mem_map.mpr ⟨g,hg,?_⟩
    rw [h.top_eq hg hD,maximum_eq]
    have hf := congrArg (fun X : Finset ℕ => X.sup id) he.support
    simp only [sup_image,Function.id_comp] at hf
    exact hf.symm
  · intro hn
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hn
    obtain ⟨D,hd⟩ := List.exists_mem_of_ne_nil g (h.nonempty g hg)
    obtain ⟨hv,hp⟩ := h.correct g hg D hd
    exact ⟨D.toFinset,hv,hp,((h.top_eq hg hd).trans (maximum_eq D)).symm⟩

theorem profile_nil (k : ℕ) : profile (combine k []) = ((0,0),0,0) := rfl

theorem profile_cons (h : record M k [] = a) (ht : profile (combine k ms) = b) :
    profile (combine k (M::ms)) = joinData a b := by
  change profile (table M k ++ combine k ms) = _
  change profile (table M k) = _ at h
  rw [profile_append,h,ht]

theorem profile_9 :
    profile (combine 9 (candidates 9)) =
    ((253,605),bits [1,2,4,6],bits [30,48,60,72,80,108,144,192]) :=
  profile_cons data_48_9 (profile_cons data_60_9 (profile_cons data_72_9 (profile_cons data_80_9 (profile_cons data_96_9 (profile_cons data_108_9 (profile_cons data_144_9 (profile_cons data_192_9 (profile_nil 9))))))))

theorem profile_10 :
    profile (combine 10 (candidates 10)) =
    ((1784,6777),bits [1,2,4,6,12],bits [30,40,45,48,60,72,90,96,108,120,144,160,216,288,384]) :=
  profile_cons data_60_10 (profile_cons data_72_10 (profile_cons data_90_10 (profile_cons data_96_10 (profile_cons data_108_10 (profile_cons data_120_10 (profile_cons data_144_10 (profile_cons data_160_10 (profile_cons data_192_10 (profile_cons data_216_10 (profile_cons data_288_10 (profile_cons data_384_10 (profile_nil 10))))))))))))

theorem details {u v : List ℕ} {t : ℕ × ℕ} (hl : 5 ≤ k) (hk : k ≤ 10)
    (he : profile (combine k (candidates k)) = (t,bits u,bits v)) (n : ℕ) :
    (Multiplicity k n ↔ n ∈ u) ∧ (Largest k n ↔ n ∈ v) := by
  have h₁ := congrArg (fun d : Data => d.2.1) he
  have h₂ := congrArg (fun d : Data => d.2.2) he
  simp only [profile] at h₁ h₂
  rw [multiplicity_iff hl hk,largest_iff hl hk,←bits_mem,←bits_mem u,
    ←bits_mem _ n,←bits_mem v,h₁,h₂]
  simp

theorem summary_9 (n : ℕ) :
    (Multiplicity 9 n ↔ n ∈ [1,2,4,6]) ∧
    (Largest 9 n ↔ n ∈ [30,48,60,72,80,108,144,192]) :=
  details (by decide) (by decide) profile_9 n

theorem summary_10 (n : ℕ) :
    (Multiplicity 10 n ↔ n ∈ [1,2,4,6,12]) ∧
    (Largest 10 n ↔ n ∈ [30,40,45,48,60,72,90,96,108,120,144,160,216,288,384]) :=
  details (by decide) (by decide) profile_10 n

end Early.Cover.Table
