import Early.Ramsey62K16Degree

/-! Labeling the three color classes around the distinguished vertex.
Any edge of the prescribed cycle color can be the first edge. -/
open Finset
namespace Early.Ramsey.FKR.K16

variable {c : Coloring} {i j k : D} {x a b d e : P}

structure Pentagon (c : Coloring) (x : P) (i j k : D) where
  vertex : I → P
  mem : ∀ u, vertex u ∈ nb c i x
  inj : Function.Injective vertex
  color : ∀ u v, u ≠ v → c (vertex u) (vertex v) = edge j k u v

lemma Pentagon.image (h : Good c) (p : Pentagon c x i j k) : univ.image p.vertex = nb c i x := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun u _ => p.mem u
  · rw [card_image_of_injective _ p.inj,card_univ,Fintype.card_fin]
    exact (degree h _ _).le

lemma other_color {d : D} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h₁ : d ≠ i) (h₂ : d ≠ j) : d=k := by
  revert i j k d
  decide +kernel

lemma two_neighbors (h : Good c) (hij : i ≠ j)
    (ha : a ∈ nb c i x) (hb : b ∈ nb c i x) (hab : a ≠ b) (he : c a b = j) :
    ∃ v, v ∈ nb c i x ∧ b ≠ v ∧ a ≠ v ∧ c a v = j ∧
    nb c i x ∩ nb c j a = {b,v} := by
  let s := nb c i x ∩ nb c j a
  have hs : s.card=2 := cross_degree h ha hij
  have hb' : b ∈ s := mem_inter.mpr ⟨hb,mem_nb.mpr ⟨hab,he⟩⟩
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (s.erase b).card by
    rw [card_erase_of_mem hb',hs]; decide)
  obtain ⟨hvb,hv⟩ := mem_erase.mp hv
  obtain ⟨hv',hv''⟩ := mem_inter.mp hv
  refine ⟨v,hv',hvb.symm,(mem_nb.mp hv'').1,(mem_nb.mp hv'').2,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset hb' (singleton_subset_iff.mpr hv)
  · rw [cross_degree h ha hij,card_insert_of_notMem (by simp [hvb.symm]),card_singleton]

lemma anchored (h : Good c) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : a ∈ nb c i x) (hb : b ∈ nb c i x) (hab : a ≠ b) (eab : c a b=j) :
    ∃ p : Pentagon c x i j k, p.vertex 0=a ∧ p.vertex 1=b := by
  obtain ⟨e,he,hbe,hae,eae,hs⟩ := two_neighbors h hij ha hb hab eab
  have eba := (h.symm _ _).trans eab
  obtain ⟨u,hu,hau,hbu,ebu,ht⟩ := two_neighbors h hij hb ha hab.symm eba
  have eau := other_color hij hik hjk (avoid h ha hu hau)
    (avoid h (mem_nb.mpr ⟨hab.symm,eba⟩) (mem_nb.mpr ⟨hbu,ebu⟩) hau)
  have ebe := other_color hij hik hjk (avoid h hb he hbe)
    (avoid h (mem_nb.mpr ⟨hab,eab⟩) (mem_nb.mpr ⟨hae,eae⟩) hbe)
  have hue : u ≠ e := by rintro rfl; exact hjk (eae.symm.trans eau)
  have hcard : ({a,b,u,e} : Finset P).card < (nb c i x).card := by
    rw [degree h]
    have h₁ := card_insert_le a ({b,u,e} : Finset P)
    have h₂ := card_insert_le b ({u,e} : Finset P)
    have h₃ := card_insert_le u ({e} : Finset P)
    rw [card_singleton] at h₃
    omega
  obtain ⟨d,hd,hnd⟩ := exists_mem_notMem_of_card_lt_card hcard
  simp only [mem_insert,mem_singleton,not_or] at hnd
  obtain ⟨hda,hdb,hdu,hde⟩ := hnd
  change d ≠ a at hda
  change d ≠ b at hdb
  change d ≠ u at hdu
  change d ≠ e at hde
  have ead := other_color hij hik hjk (avoid h ha hd hda.symm) (by
    intro hf
    have hz : d ∈ nb c i x ∩ nb c j a := mem_inter.mpr ⟨hd,mem_nb.mpr ⟨hda.symm,hf⟩⟩
    rw [hs] at hz
    simp [hdb,hde] at hz)
  have ebd := other_color hij hik hjk (avoid h hb hd hdb.symm) (by
    intro hf
    have hz : d ∈ nb c i x ∩ nb c j b := mem_inter.mpr ⟨hd,mem_nb.mpr ⟨hdb.symm,hf⟩⟩
    rw [ht] at hz
    simp [hda,hdu] at hz)
  have edu := other_color hik hij hjk.symm (avoid h hd hu hdu)
    (avoid h (mem_nb.mpr ⟨hda.symm,ead⟩) (mem_nb.mpr ⟨hau,eau⟩) hdu)
  have ede := other_color hik hij hjk.symm (avoid h hd he hde)
    (avoid h (mem_nb.mpr ⟨hdb.symm,ebd⟩) (mem_nb.mpr ⟨hbe,ebe⟩) hde)
  have eue := other_color hij hik hjk (avoid h hu he hue)
    (avoid h (mem_nb.mpr ⟨hdu,edu⟩) (mem_nb.mpr ⟨hde,ede⟩) hue)
  let v : I → P := (⟨a,b,u,d,e⟩ : Five P).get
  refine ⟨⟨v,?_,?_,?_⟩,rfl,rfl⟩
  · intro i
    fin_cases i <;> first | exact ha | exact hb | exact hu | exact hd | exact he
  · intro s t
    fin_cases s <;> fin_cases t <;> simp [v,Five.get,hab,hae,hau,hbu,hbe,hue,hda,hdb,hdu,hde,
      hab.symm,hae.symm,hau.symm,hbu.symm,hbe.symm,hue.symm,hda.symm,hdb.symm,hdu.symm,hde.symm]
  · intro s t hst
    fin_cases s <;> fin_cases t
    · exact (hst rfl).elim
    · exact eab
    · exact eau
    · exact ead
    · exact eae
    · rw [h.symm]; exact eab
    · exact (hst rfl).elim
    · exact ebu
    · exact ebd
    · exact ebe
    · rw [h.symm]; exact eau
    · rw [h.symm]; exact ebu
    · exact (hst rfl).elim
    · rw [h.symm]; exact edu
    · exact eue
    · rw [h.symm]; exact ead
    · rw [h.symm]; exact ebd
    · exact edu
    · exact (hst rfl).elim
    · exact ede
    · rw [h.symm]; exact eae
    · rw [h.symm]; exact ebe
    · rw [h.symm]; exact eue
    · rw [h.symm]; exact ede
    · exact (hst rfl).elim

end Early.Ramsey.FKR.K16
