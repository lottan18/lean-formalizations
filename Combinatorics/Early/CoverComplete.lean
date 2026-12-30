import Early.CoverBound

/-! Exhaustiveness of the support and orbit search. Each new class
of an irredundant completion covers a presently uncovered row.
Minimizing its residue within the orbit of completions leaves the
earlier classes unchanged. -/
open Finset
namespace Early.Cover.Table

variable {M m k i r : ℕ} {ms : List ℕ} {s : Node} {ss : List Node} {S T : System}

theorem Well.representative (hw : Well M s) (h : Member i S) (he : period S = M)
    (hm : 0 < m) (hn : m ∉ s.sys.image Prod.snd)
    (hu : s.sys ⊆ S) (hc : (r,m) ∈ S) :
    ∃ t ∈ choices M s m, ∃ T, Equivalent S T ∧ (step M s m t).sys ⊆ T := by
  obtain ⟨T,t,het,hst,ht,hle⟩ := choose_residue h hu hc
  have hT := h.transport het
  have hp := het.period_eq.symm.trans he
  refine ⟨t,?_,T,het,by rw [sys_step]; exact insert_subset ht hst⟩
  refine List.mem_filter.mpr ⟨List.mem_eraseDups.mpr ?_,?_⟩
  · have hd' : Cover.divides T M := fun _ hc' => (divides_period hc').trans (dvd_of_eq hp)
    obtain ⟨x,hx,hx',hn'⟩ := private_exists hT.2.2.2.1 hT.2.2.2.2
      (show 0 < M by rw [←hp]; exact hT.1.period_pos) hd' ht
    refine List.mem_map.mpr ⟨x,(hw.rows.2 x).mpr ⟨hx,?_⟩,hx'⟩
    refine fun h => hn' (h.mono ?_)
    intro c hc
    exact mem_erase.mpr ⟨fun hh => hn (mem_image.mpr ⟨c,hc,congrArg Prod.snd hh⟩),hst hc⟩
  · apply List.all_eq_true.mpr
    intro g hg
    obtain ⟨⟨b,hb⟩,hf⟩ := (hw.stabilizes.lift hw.period_pos hm hw.valid
      hw.period_eq hw.period_dvd).fixes g hg
    have ha : Equivalent T (affine g.1 g.2 T) := ⟨g.1,b,g.2,by rw [hp]; exact hb,rfl⟩
    apply decide_eq_true
    refine hle _ _ (Equivalent.trans h.1 het ha) (fun c hc => ?_) ?_
    · exact mem_image.mpr ⟨c,hst hc,hf _ hc⟩
    · exact mem_image.mpr ⟨(t,m),ht,act_nat g _ _⟩

theorem todo_transfer (he : Equivalent S T) (hd : Distinct T) (hu : s.sys ⊆ T)
    (ht : ∀ c ∈ S, c ∉ s.sys → c.2 ∈ ms) :
    ∀ c ∈ T, c ∉ s.sys → c.2 ∈ ms := by
  intro c hc hn
  have hh : c.2 ∈ S.image Prod.snd := by rw [he.support]; exact mem_image_of_mem _ hc
  obtain ⟨d,hd',hd''⟩ := mem_image.mp hh
  rw [←hd'']
  exact ht d hd' (fun hds => hn ((hd (hu hds) hc hd'') ▸ hds))

theorem complete_zero (hs : s ∈ ss) (hw : Well M s) (hm : 0 < M)
    (h : Member i S) (hp : period S = M) (ho : ∃ c ∈ S, ¬ 2 ∣ c.2)
    (hu : s.sys ⊆ S) (hk : S.card = s.sys.card+0) (ms : List ℕ) :
    ∃ C ∈ (search M ms 0 ss).flatten, Equivalent S C.toFinset := by
  have he := eq_of_subset_of_card_le hu hk.le
  subst S
  have ht : done M s := (hw.finished hm).mpr ⟨hp,h.2.2.1.symm ▸ h,ho⟩
  have hh : s.prefixRev ∈ (ss.filter (done M)).map Node.prefixRev :=
    List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hs,ht⟩,rfl⟩
  refine ⟨s.prefixRev,?_,Equivalent.refl hw.valid⟩
  have hn := List.ne_nil_of_mem hh
  rw [search,if_neg (by rw [List.isEmpty_iff]; exact hn)]
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using hh

theorem complete (hs : s ∈ ss) (hw : Well M s) (hm : 0 < M)
    (hl : Legal M ms) (h : Member i S) (hp : period S = M)
    (ho : ∃ c ∈ S, ¬ 2 ∣ c.2) (hu : s.sys ⊆ S)
    (ht : ∀ c ∈ S, c ∉ s.sys → c.2 ∈ ms)
    (hf : ∀ d ∈ ms, d ∉ s.sys.image Prod.snd) (hk : S.card = s.sys.card+k) :
    ∃ C ∈ (search M ms k ss).flatten, Equivalent S C.toFinset := by
  induction ms generalizing k s ss S with
  | nil =>
    have hx := hw.active hl hu ht h.1 h.2.1 h.2.2.2.1 hp hk
    have he : k = 0 := by simpa using hx.2
    subst k
    exact complete_zero hs hw hm h hp ho hu hk []
  | cons m ms ih =>
    cases k with
    | zero => exact complete_zero hs hw hm h hp ho hu hk _
    | succ k =>
      let us := ss.filter (active M (k+1) (m::ms))
      obtain ⟨ha,hk'⟩ := hw.active hl hu ht h.1 h.2.1 h.2.2.2.1 hp hk
      have hs' : s ∈ us := List.mem_filter.mpr ⟨hs,ha⟩
      have hn : (us.isEmpty || decide (ms.length < k)) = false := by
        have hu := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hs')
        rw [hu,Bool.false_or,decide_eq_false_iff_not]
        simpa using hk'
      rw [search,if_neg (by rw [hn]; decide),List.flatten_append]
      by_cases he : ∃ r, (r,m) ∈ S
      · obtain ⟨r,hr⟩ := he
        obtain ⟨h₂,hd⟩ := hl.entries m (List.mem_cons_self ..)
        have hf' := hf m (List.mem_cons_self ..)
        obtain ⟨t,ht',T,he,hT⟩ := hw.representative h hp (by omega) hf' hu hr
        have hmem := h.transport he
        have hw' := hw.next h₂ hd hf' (choice_spec (by omega) ht').1
        have hs'' : step M s m t ∈ extend M m us :=
          List.mem_flatMap_of_mem hs' (List.mem_map_of_mem ht')
        have ho' : ∃ c ∈ T, ¬ 2 ∣ c.2 := by
          obtain ⟨c,hc,hc'⟩ := ho
          have hx : c.2 ∈ T.image Prod.snd := by rw [←he.support]; exact mem_image_of_mem _ hc
          obtain ⟨d,hd,hd'⟩ := mem_image.mp hx
          exact ⟨d,hd,hd'.symm ▸ hc'⟩
        obtain ⟨C,hC,hE⟩ := ih (k := k) hs'' hw' hl.tail hmem (he.period_eq.symm.trans hp) ho' hT
          (by
            rw [sys_step] at hT ⊢
            intro c hc hne
            have hh := todo_transfer he hmem.2.1 (insert_subset_iff.mp hT).2 ht c hc
              (fun hc' => hne (mem_insert_of_mem hc'))
            exact (List.mem_cons.mp hh).resolve_left fun he' => hne
              ((hmem.2.1 hc (insert_subset_iff.mp hT).1 he').symm ▸ mem_insert_self _ _))
          (by
            rw [sys_step,image_insert]
            intro d hd' hu'
            rcases mem_insert.mp hu' with rfl|hu'
            · exact hl.fresh hd'
            · exact hf d (List.mem_cons_of_mem _ hd') hu')
          (by
            rw [sys_step,card_insert_of_notMem (fun hg => hf' (mem_image_of_mem _ hg)),
              hmem.2.2.1,←h.2.2.1,hk]
            omega)
        exact ⟨C,List.mem_append_right _ hC,Equivalent.trans h.1 he hE⟩
      · have ht' : ∀ c ∈ S, c ∉ s.sys → c.2 ∈ ms := by
          rintro ⟨r,d⟩ hc hne
          exact (List.mem_cons.mp (ht _ hc hne)).resolve_left fun he' =>
            he ⟨r,(show d=m from he') ▸ hc⟩
        obtain ⟨C,hC,hE⟩ := ih hs' hw hl.tail h hp ho hu ht'
          (fun d hd => hf d (List.mem_cons_of_mem _ hd)) hk
        exact ⟨C,List.mem_append_left _ hC,hE⟩


theorem table_complete (h : Member k S) (he : period S = M)
    (ho : ∃ c ∈ S, ¬ 2 ∣ c.2) :
    ∃ C ∈ (table M k).flatten, Equivalent S C.toFinset := by
  have hm : 0 < M := he ▸ h.1.period_pos
  have hx : (start M).sys = ∅ := by simp [Node.sys,start]
  refine complete (List.mem_singleton_self _) (start_well hm) hm (mods_legal hm) h he ho
    (by simp [hx]) ?_ (by simp [hx]) (by simp [hx,h.2.2.1])
  exact fun c hc _ => (mem_mods hm).mpr ⟨(h.1 c hc).1,(divides_period hc).trans (dvd_of_eq he)⟩

end Early.Cover.Table
