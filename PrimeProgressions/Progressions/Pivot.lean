import Progressions.Rank
open Polynomial Finset
noncomputable section
namespace Progressions.PET
open scoped Classical
variable {ι : Type} {n D : ℕ}

def based (p : ι → Polynomial R) (a b : ι) := p b - p a

theorem higher (s : Finset ι) (p : ι → Polynomial R) (a : ι)
    (j : ℕ) (h : (p a).natDegree < j) :
    levels s (based p a) j = levels s p j := by
  have he (b : ι) : (based p a b).natDegree = j ↔ (p b).natDegree = j := by
    by_cases hb : (p a).natDegree < (p b).natDegree
    · rw [based,natDegree_sub_eq_left_of_natDegree_lt hb]
    have h₁ := (natDegree_sub_le (p b) (p a)).trans_lt (max_lt (by omega) h)
    unfold based
    omega
  unfold levels
  simp only [he]
  apply image_congr
  intro b _
  simp [based,coeff_eq_zero_of_natDegree_lt h]

theorem fewer (s : Finset ι) (p : ι → Polynomial R) (a : ι) (ha : a ∈ s)
    (h : ∀ b ∈ s, (p a).natDegree ≤ (p b).natDegree) (hp : 0 < (p a).natDegree) :
    let j := (p a).natDegree
    (levels s (based p a) j).card < (levels s p j).card := by
  let j := (p a).natDegree
  let z := (p a).coeff j
  have hz : z ∈ levels s p j := mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩,rfl⟩
  let f := fun x : R => x-z
  have hs : levels s (based p a) j ⊆ ((levels s p j).erase z).image f := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨hbs,he⟩ := mem_filter.mp hb
    have hh : (p b).natDegree = j := by
      rcases (h b hbs).eq_or_lt with hq|hq
      · exact hq.symm
      rw [based,natDegree_sub_eq_left_of_natDegree_lt hq] at he
      exact he
    refine mem_image.mpr ⟨(p b).coeff j,mem_erase.mpr ⟨?_,
      mem_image.mpr ⟨b,mem_filter.mpr ⟨hbs,hh⟩,rfl⟩⟩,by simp [f,z,based]⟩
    intro hc
    have hn : based p a b ≠ 0 := by
      intro hh'
      rw [hh',natDegree_zero] at he
      exact hp.ne he
    have ht := coeff_natDegree (p:=based p a b)
    rw [he,based,coeff_sub,hc,show z = (p a).coeff j from rfl,sub_self] at ht
    exact leadingCoeff_ne_zero.mpr hn ht.symm
  exact lt_of_le_of_lt ((card_le_card hs).trans card_image_le) (card_erase_lt_of_mem hz)

def Extreme (s : Finset ι) (p : ι → Polynomial R) (r a : ι) : Prop :=
  a ∈ s ∧ ∀ b ∈ s, (p r - p b).natDegree ≤ (p r - p a).natDegree

theorem choose (s : Finset ι) (p : ι → Polynomial R) (r : ι)
    (hr : r ∈ s) (h : ∀ b ∈ s, (p b).natDegree ≤ (p r).natDegree) :
    ∃ a, Extreme s p r a ∧ ∀ b ∈ s, (p a).natDegree ≤ (p b).natDegree := by
  obtain ⟨a,ha,hm⟩ := exists_min_image s (fun b => (p b).natDegree) ⟨r,hr⟩
  rcases (h a ha).eq_or_lt with he|ht
  · obtain ⟨b,hb,hh⟩ := exists_max_image s (fun i => (p r - p i).natDegree) ⟨r,hr⟩
    exact ⟨b,⟨hb,hh⟩,fun c hc => (h b hb).trans (he.ge.trans (hm c hc))⟩
  refine ⟨a,⟨ha,?_⟩,hm⟩
  intro b hb
  rw [natDegree_sub_eq_left_of_natDegree_lt ht]
  exact (natDegree_sub_le _ _).trans (max_le le_rfl (h b hb))

end Progressions.PET
