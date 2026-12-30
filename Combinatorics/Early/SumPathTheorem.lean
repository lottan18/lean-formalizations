import Early.SumPathData
import Early.SumFreiman

/-! The sum-side proof of §2.1. The normalization and the path
calculations apply to every positive set in the stated cardinality range. -/
open Finset
open scoped Pointwise
namespace Early.SumProduct.Paths

theorem paths {k : ℕ} (hk : 4 ≤ k) (hu : k ≤ 7) :
    ∃ ps, run k (casesFor k) ps = true := by
  rcases show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega with rfl | rfl | rfl | rfl
  · exact ⟨_,checked4⟩
  · exact ⟨_,checked5⟩
  · exact ⟨_,checked6⟩
  · exact ⟨_,checked7⟩

theorem sum_side {A : Finset ℕ} (hp : ∀ a ∈ A, 0 < a)
    (hk : 4 ≤ A.card) (hu : A.card ≤ 7)
    (hs : (A+A).card ≤ 3*A.card-4) : 3*A.card-3 ≤ (A*A).card := by
  obtain ⟨x,d,M,S,hx,hd,hz,hb,hc,he,hM⟩ := Freiman.progression hp (by omega) hs
  obtain ⟨s,hmem,hS⟩ := casesFor_complete hc hz (fun i hi => by have := hb i hi; omega)
  obtain ⟨ps,hps⟩ := paths hk hu
  obtain ⟨p,hp'⟩ := run_sound hps hmem
  apply at_least hx hd hp'
  intro a ha
  have ha' : a ∈ S := hS ▸ List.mem_toFinset.mpr ha
  rw [he]
  exact mem_image_of_mem _ ha'

theorem count_paths :
    (casesFor 4).length + (casesFor 5).length + (casesFor 6).length +
    (casesFor 7).length = 285 := by decide +kernel

end Early.SumProduct.Paths
