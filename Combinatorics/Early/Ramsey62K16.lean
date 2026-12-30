import Early.Ramsey62K16Legal
import Early.Ramsey62K16Labels

/-! The K₁₆ classification used by Fettes, Kramer and Radziszowski.
We use Kalbfleisch and Stanton's pentagons and enumerate the three
rectangular blocks directly. The proof avoids their intermediate
classification of the individual color graphs. The two arrays used
for the final comparison are those of Tatarevic, §2.1. -/
open Finset
namespace Early.Ramsey.FKR
namespace K16

open Slot
variable {c : Coloring} {x : P} (F : Frame c x)

def Frame.atSlot : Slot → P
  | center => x
  | a i => F.A.vertex i
  | b i => F.B.vertex i
  | d i => F.C.vertex i

lemma Frame.surj (h : Good c) : Function.Surjective F.atSlot := by
  intro y
  by_cases hy : x=y
  · exact ⟨center,hy⟩
  have ht : y ∈ nb c (c x y) x := mem_nb.mpr ⟨hy,rfl⟩
  generalize c x y=i at ht
  fin_cases i
  · change y ∈ nb c 0 x at ht
    rw [←F.A.image h] at ht
    obtain ⟨u,_,hu⟩ := mem_image.mp ht
    exact ⟨a u,hu⟩
  · change y ∈ nb c 1 x at ht
    rw [←F.B.image h] at ht
    obtain ⟨u,_,hu⟩ := mem_image.mp ht
    exact ⟨b u,hu⟩
  · change y ∈ nb c 2 x at ht
    rw [←F.C.image h] at ht
    obtain ⟨u,_,hu⟩ := mem_image.mp ht
    exact ⟨d u,hu⟩

lemma Frame.read_eq (h : Good c) (s t : Slot) (hst : s ≠ t) :
    c (F.atSlot s) (F.atSlot t) = read (tab F.ab) (tab F.cd) s t := by
  cases s <;> cases t
  · exact (hst rfl).elim
  · exact (mem_nb.mp (F.A.mem _)).2
  · exact (mem_nb.mp (F.B.mem _)).2
  · exact (mem_nb.mp (F.C.mem _)).2
  · exact (h.symm _ _).trans (mem_nb.mp (F.A.mem _)).2
  · exact F.A.color _ _ (fun e => hst (congrArg Slot.a e))
  · simp only [atSlot,read,ab,tab_get]
  · simp only [atSlot,read,cd,ca,tab_get]; exact h.symm _ _
  · exact (h.symm _ _).trans (mem_nb.mp (F.B.mem _)).2
  · simp only [atSlot,read,ab,tab_get]; exact h.symm _ _
  · exact F.B.color _ _ (fun e => hst (congrArg Slot.b e))
  · simp only [atSlot,read,cd,cb,tab_get]; exact h.symm _ _
  · exact (h.symm _ _).trans (mem_nb.mp (F.C.mem _)).2
  · simp only [atSlot,read,cd,ca,tab_get]
  · simp only [atSlot,read,cd,cb,tab_get]
  · exact F.C.color _ _ (fun e => hst (congrArg Slot.d e))

end K16
open K16

theorem k16 {c : P → P → D} (h : Good c) : Represented c := by
  obtain ⟨F⟩ := framed h 0
  obtain ⟨t,f,p,he⟩ := isomorphic (F.mem h)
  choose g hg using F.surj h
  have gi : Function.Injective g := Function.LeftInverse.injective (f:=g) (g:=F.atSlot) hg
  refine ⟨t,⟨fun x => f (g x),f.injective.comp gi⟩,p,?_⟩
  intro x y hxy
  have ht := F.read_eq h (g x) (g y) (gi.ne hxy)
  rw [hg,hg] at ht
  exact ht.trans (he _ _ (gi.ne hxy))

end Early.Ramsey.FKR
