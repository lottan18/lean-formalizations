import Early.CoverNode

/-! Separation of the orbits within a fixed support.
Related uses units modulo M even before the partial systems have
period M. -/
open Finset
namespace Early.Cover.Table

def Related (M : ℕ) (S T : System) :=
  ∃ a n : ℤ, UnitMod M a ∧ affine a n S = T

structure Bundle (M : ℕ) (L : Finset ℕ) (ss : List Node) : Prop where
  well : ∀ s ∈ ss, Well M s
  support : ∀ s ∈ ss, s.sys.image Prod.snd = L
  separate : ss.Pairwise (fun s t => ¬ Related M s.sys t.sys)

variable {M m r u : ℕ} {S T : System} {s t : Node} {ss : List Node} {a n : ℤ} {L : Finset ℕ}

theorem Related.symm (he : Related M s.sys T) (h : Well M s) : Related M T s.sys := by
  obtain ⟨a,n,⟨b,hb⟩,rfl⟩ := he
  have hd : period s.sys ∣ M := h.period_eq ▸ h.period_dvd
  exact ⟨b,-(b*n),⟨a,by rw [mul_comm]; exact hb⟩,
    affine_inverse h.valid (hb.of_dvd (Nat.cast_dvd_cast hd)) _⟩

theorem remove_last (hs : m ∉ S.image Prod.snd) (ht : m ∉ T.image Prod.snd)
    (h : affine a n (insert (r,m) S) = insert (u,m) T) :
    act a n (r,m) = (u,m) ∧ affine a n S = T := by
  unfold affine at *
  rw [image_insert] at h
  have hc : act a n (r,m) ∈ insert (u,m) T := h ▸ mem_insert_self _ _
  have he := (mem_insert.mp hc).resolve_right (fun hx => ht (mem_image_of_mem _ hx))
  rw [he] at h
  have h₁ : (u,m) ∉ S.image (act a n) := by
    intro hh
    obtain ⟨c,hc,hc'⟩ := mem_image.mp hh
    exact hs (mem_image.mpr ⟨c,hc,congrArg Prod.snd hc'⟩)
  have h₂ : (u,m) ∉ T := fun h => ht (mem_image_of_mem _ h)
  have hf := congrArg (fun X : System => X.erase (u,m)) h
  simp only [erase_insert h₁,erase_insert h₂] at hf
  exact ⟨he,hf⟩

theorem Well.minimum (h : Well M s) (hm : 0 < m) (hd : m ∣ M)
    (hn : m ∉ s.sys.image Prod.snd) (hr : r ∈ choices M s m)
    (he : Related M (step M s m r).sys (step M s m u).sys) : r ≤ u := by
  obtain ⟨a,n,ha,hf⟩ := he
  rw [sys_step,sys_step] at hf
  obtain ⟨hc,ht⟩ := remove_last hn hn hf
  have hfix : Fixes s.sys a n := by
    intro c hc
    have hh : act a n c ∈ s.sys := ht ▸ mem_image_of_mem _ hc
    exact h.distinct hh hc rfl
  have hle := (h.stabilizes.lift h.period_pos hm h.valid h.period_eq h.period_dvd).allowed_min
    hm hd (choice_spec hm hr).2 ha hfix
  rwa [hc] at hle

theorem remove_duplicates (l : List ℕ) : l.eraseDups.Nodup := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,remove_duplicates _⟩
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem Bundle.filter (h : Bundle M L ss) (p : Node → Bool) : Bundle M L (ss.filter p) :=
  ⟨fun _ hs => h.well _ (List.mem_of_mem_filter hs),
   fun _ hs => h.support _ (List.mem_of_mem_filter hs),h.separate.filter _⟩

theorem Bundle.extend (h : Bundle M L ss) (hm : 2 ≤ m) (hd : m ∣ M)
    (hn : m ∉ L) : Bundle M (insert m L) (Table.extend M m ss) := by
  have hp : 0 < m := by omega
  have hf (s) (hs : s ∈ ss) : m ∉ s.sys.image Prod.snd := by rw [h.support s hs]; exact hn
  constructor
  · intro t ht
    obtain ⟨s,hs,h'⟩ := List.mem_flatMap.mp ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h'
    exact (h.well s hs).next hm hd (hf s hs) (choice_spec hp hr).1
  · intro t ht
    obtain ⟨s,hs,h'⟩ := List.mem_flatMap.mp ht
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h'
    rw [sys_step,image_insert,h.support s hs]
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro s hs
      apply List.pairwise_map.mpr
      have hnd : (choices M s m).Nodup := (remove_duplicates _).filter _
      refine hnd.pairwise_of_forall_ne fun r hr u hu hne he => ?_
      have hw := h.well s hs
      have hw' := hw.next hm hd (hf s hs) (choice_spec hp hr).1
      exact hne ((hw.minimum hp hd (hf s hs) hr he).antisymm
        (hw.minimum hp hd (hf s hs) hu (he.symm hw')))
    · refine h.separate.imp_of_mem ?_
      intro s t hs ht hne v hv w hw he
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw
      obtain ⟨a,n,ha,he⟩ := he
      rw [sys_step,sys_step] at he
      exact hne ⟨a,n,ha,(remove_last (hf s hs) (hf t ht) he).2⟩

end Early.Cover.Table
