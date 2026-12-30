import Early.Ramsey62Translate
import Early.Ramsey62Pairs

open Finset
namespace Early.Ramsey.FKR
open Pairs

variable {t : Bool} {p q : K → P}

theorem pent_result (hp : Pent t p) (hq : Pent t q) :
    ∃ w ∈ words t, matchPair t p q w := by
  obtain ⟨i,ep⟩ := through hp
  obtain ⟨q',hq',eq⟩ := Pairs.reduce hq (p 0)
  obtain ⟨j,eq'⟩ := through hq'
  obtain ⟨z,hz⟩ := supply t i
  obtain ⟨hw,hh,hf⟩ := hz (q' 0) j
  refine ⟨_,List.contains_iff_mem.mp hw,?_,?_⟩
  · have hin : Function.Injective (seed t i) := by
      intro a b e
      apply hp.1
      rw [ep,Function.comp_apply,Function.comp_apply,e]
    have : hits p q = hits (seed t i) (originMap t (q' 0) ∘ seed t j) := by
      conv_lhs => arg 1; rw [ep]
      rw [eq,shifted _ _ _ _ hin]
      exact congrArg (hits (seed t i)) eq'
    rw [this]
    exact hh
  · intro a b
    specialize hf a b
    rw [← eq'] at hf
    conv_rhs => arg 1; rw [ep]
    rw [eq,overlay_shift]
    exact hf

theorem pent_valid (hp : Pent t p) (hq : Pent t q) :
    Valid (univ.image p ∩ univ.image q).card := by
  obtain ⟨_,_,h,_⟩ := pent_result hp hq
  rw [← hits_eq hp.1]
  exact h

theorem pent_cover (hp : Pent t p) (hq : Pent t q) :
    ∃ w ∈ words t, ∀ i j, pixel w i j =
      if p i = q j then 3 else (table t (p i) (q j)).castSucc := by
  obtain ⟨w,hw,_,e⟩ := pent_result hp hq
  exact ⟨w,hw,e⟩

end Early.Ramsey.FKR
