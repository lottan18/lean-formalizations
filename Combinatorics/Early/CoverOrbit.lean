import Early.CoverSearch

/-! Affine invariance, recognition of primitive systems, and the
choice of the next representative. A transformation that leaves the
already chosen classes in the system fixes each of them individually,
since their moduli are distinct. -/
open Finset
namespace Early.Cover

variable {S T U : System} {k M m r : ℕ} {a b n : ℤ}

theorem Member.affine (h : Member k S) (ha : a.natAbs.Coprime (period S)) (n : ℤ) :
    Member k (Cover.affine a n S) := by
  obtain ⟨hv,hd,hk,hc,hi⟩ := h
  refine ⟨hv.transform a n,hd.transform a n,(hd.card_affine a n).trans hk,
    (hv.transform a n).covers_iff.mpr ((proposition_2_7 hv ha n).mp (hv.covers_iff.mp hc)),?_⟩
  intro d hd' hcov
  obtain ⟨c,hc',rfl⟩ := mem_image.mp hd'
  have ht : (Cover.affine a n S).erase (act a n c) ⊆ Cover.affine a n (S.erase c) := by
    intro e he
    obtain ⟨hne,he⟩ := mem_erase.mp he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact mem_image_of_mem _ (mem_erase.mpr ⟨fun he => hne (congrArg _ he),hf⟩)
  have he := hv.mono (erase_subset c S)
  have hp : period (S.erase c) ∣ period S := lcm_dvd (fun _ h => divides_period (mem_erase.mp h).2)
  exact hi c hc' (he.covers_iff.mpr ((proposition_2_7 he (ha.of_dvd_right hp) n).mpr
    ((he.transform a n).covers_iff.mp (fun x => (hcov x).mono ht))))

theorem Member.transport (h : Member k S) (e : Equivalent S T) : Member k T := by
  obtain ⟨a,b,n,ha,rfl⟩ := e
  exact h.affine ((inverse_iff _ _).mp ⟨b,ha⟩) n

theorem Equivalent.support (h : Equivalent S T) : S.image Prod.snd = T.image Prod.snd := by
  obtain ⟨a,b,n,_,rfl⟩ := h
  rw [affine,image_image]; rfl

theorem Equivalent.period_eq (h : Equivalent S T) : period S = period T := by
  obtain ⟨a,b,n,_,rfl⟩ := h
  exact (period_affine _ _ _).symm

theorem Member.halve (h : Member k S) (he : ∀ c ∈ S, 2 ∣ c.2) (ho : (1,2) ∈ S) :
    ∃ T, Member (k-1) T ∧ S = delta T := by
  let T := (S.erase (1,2)).image (fun c => (c.1/2,c.2/2))
  have hs (c : Class) (hc : c ∈ S.erase (1,2)) :
      2 ≤ c.2/2 ∧ c.1/2 < c.2/2 ∧ twice (c.1/2,c.2/2) = c := by
    obtain ⟨hn,hc⟩ := mem_erase.mp hc
    have hm := he c hc
    have hv := h.1 c hc
    have hne : c.2 ≠ 2 := fun hu => hn (h.2.1 hc ho hu)
    have hr := no_containment h.2.2.2.1 h.2.2.2.2 ho hc hn.symm
    simp [containsClass,hm] at hr
    refine ⟨by omega,by omega,Prod.ext ?_ ?_⟩ <;> simp only [twice] <;> omega
  have hv : Valid T := by
    intro c hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
    exact ⟨(hs d hd).1,(hs d hd).2.1⟩
  have hu : S = delta T := by
    unfold delta T
    rw [image_image,Function.comp_def,image_congr (g := id) (fun c hc => (hs c hc).2.2),
      image_id,insert_erase ho]
  refine ⟨T,(proposition_2_9 hv).mp ?_,hu⟩
  have hk := (five_lower h.1 h.2.1 h.2.2.2.1).trans h.2.2.1.le
  rw [←hu,show k-1+1=k by omega]
  exact h

theorem primitive_iff_odd (h : Member k S) (hk : k ≤ 10) :
    Primitive k S ↔ ∃ c ∈ S, ¬ 2 ∣ c.2 := by
  refine ⟨fun hp => ?_,primitive_of_odd⟩
  by_contra! he
  obtain ⟨⟨r,m⟩,hr,hm⟩ := min_two h.1 h.2.1 h.2.2.2.1 (h.2.2.1.le.trans hk)
  change m = 2 at hm
  subst m
  have hl : r < 2 := (h.1 _ hr).2
  interval_cases r
  · have ht : Member k (affine 1 1 S) := h.affine (by simp) _
    have hu : ∀ c ∈ affine 1 1 S, 2 ∣ c.2 := by
      intro c hc
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
      exact he d hd
    have ho : (1,2) ∈ affine 1 1 S := mem_image_of_mem (act 1 1) hr
    obtain ⟨T,hT,he⟩ := ht.halve hu ho
    exact (hp T hT).2 he
  · obtain ⟨T,hT,he⟩ := h.halve he hr
    exact (hp T hT).1 he


theorem choose_residue (h : Member k S) (hs : U ⊆ S) (hc : (r,m) ∈ S) :
    ∃ T t, Equivalent S T ∧ U ⊆ T ∧ (t,m) ∈ T ∧
      ∀ R t', Equivalent S R → U ⊆ R → (t',m) ∈ R → t ≤ t' := by
  classical
  let F := (range m).filter fun t => ∃ T, Equivalent S T ∧ U ⊆ T ∧ (t,m) ∈ T
  have ht : F.Nonempty := ⟨r,mem_filter.mpr
    ⟨mem_range.mpr (h.1 _ hc).2,S,Equivalent.refl h.1,hs,hc⟩⟩
  obtain ⟨T,he,hu,hc'⟩ := (mem_filter.mp (min'_mem F ht)).2
  refine ⟨T,_,he,hu,hc',fun R t' hr hp hq => min'_le _ _ ?_⟩
  exact mem_filter.mpr ⟨mem_range.mpr ((h.transport hr).1 _ hq).2,R,hr,hp,hq⟩

end Early.Cover
