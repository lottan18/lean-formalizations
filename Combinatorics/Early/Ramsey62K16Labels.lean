import Early.Ramsey62K16Catalog
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum

/-! Explicit isomorphisms of the 24 normalized arrays with the
two templates. The verifier checks injectivity and all ordered
pairs of distinct vertices in the kernel. -/
open Finset
namespace Early.Ramsey.FKR.K16

inductive Slot where
  | center
  | a (i : I)
  | b (i : I)
  | d (i : I)
  deriving DecidableEq, Fintype

open Slot

def read (m : Matrix) (e : Completion) : Slot → Slot → D
  | center,center => 0
  | center,a _ | a _,center => 0
  | center,b _ | b _,center => 1
  | center,d _ | d _,center => 2
  | a i,a j => edge 2 1 i j
  | b i,b j => edge 2 0 i j
  | d i,d j => edge 1 0 i j
  | a i,b j | b j,a i => (m.get i).get j
  | a i,d j | d j,a i => (e.get j).1.get i
  | b i,d j | d j,b i => (e.get j).2.get i

structure Label where
  twist : Bool
  x : P
  va : Five P
  vb : Five P
  vd : Five P

def Label.send (l : Label) : Slot → P
  | center => l.x
  | a i => l.va.get i
  | b i => l.vb.get i
  | d i => l.vd.get i

def labels : List Label :=
  [⟨true,0,⟨12,1,8,15,10⟩,⟨13,3,7,2,11⟩,⟨4,6,5,14,9⟩⟩,
   ⟨true,0,⟨12,1,8,15,10⟩,⟨13,3,7,2,11⟩,⟨6,4,9,14,5⟩⟩,
   ⟨true,0,⟨12,10,15,8,1⟩,⟨13,3,7,2,11⟩,⟨6,4,9,14,5⟩⟩,
   ⟨true,0,⟨12,10,15,8,1⟩,⟨13,3,7,2,11⟩,⟨4,6,5,14,9⟩⟩,
   ⟨true,0,⟨1,12,10,15,8⟩,⟨13,11,2,7,3⟩,⟨14,9,4,6,5⟩⟩,
   ⟨true,0,⟨1,12,10,15,8⟩,⟨13,11,2,7,3⟩,⟨9,14,5,6,4⟩⟩,
   ⟨true,0,⟨10,12,1,8,15⟩,⟨2,11,13,3,7⟩,⟨6,5,14,9,4⟩⟩,
   ⟨true,0,⟨10,12,1,8,15⟩,⟨2,11,13,3,7⟩,⟨5,6,4,9,14⟩⟩,
   ⟨false,0,⟨1,8,12,10,15⟩,⟨11,13,3,7,2⟩,⟨9,14,5,6,4⟩⟩,
   ⟨false,0,⟨1,8,12,10,15⟩,⟨11,13,3,7,2⟩,⟨14,9,4,6,5⟩⟩,
   ⟨true,0,⟨1,8,15,10,12⟩,⟨11,13,3,7,2⟩,⟨9,14,5,6,4⟩⟩,
   ⟨true,0,⟨1,8,15,10,12⟩,⟨11,13,3,7,2⟩,⟨14,9,4,6,5⟩⟩,
   ⟨true,0,⟨1,12,10,15,8⟩,⟨11,13,3,7,2⟩,⟨14,9,4,6,5⟩⟩,
   ⟨true,0,⟨1,12,10,15,8⟩,⟨11,13,3,7,2⟩,⟨9,14,5,6,4⟩⟩,
   ⟨false,0,⟨1,8,12,10,15⟩,⟨13,11,2,7,3⟩,⟨9,14,5,6,4⟩⟩,
   ⟨false,0,⟨1,8,12,10,15⟩,⟨13,11,2,7,3⟩,⟨14,9,4,6,5⟩⟩,
   ⟨true,0,⟨1,8,15,10,12⟩,⟨13,11,2,7,3⟩,⟨9,14,5,6,4⟩⟩,
   ⟨true,0,⟨1,8,15,10,12⟩,⟨13,11,2,7,3⟩,⟨14,9,4,6,5⟩⟩,
   ⟨true,0,⟨10,12,1,8,15⟩,⟨11,2,7,3,13⟩,⟨6,5,14,9,4⟩⟩,
   ⟨true,0,⟨10,12,1,8,15⟩,⟨11,2,7,3,13⟩,⟨5,6,4,9,14⟩⟩,
   ⟨true,0,⟨12,1,8,15,10⟩,⟨3,13,11,2,7⟩,⟨4,6,5,14,9⟩⟩,
   ⟨true,0,⟨12,1,8,15,10⟩,⟨3,13,11,2,7⟩,⟨6,4,9,14,5⟩⟩,
   ⟨true,0,⟨12,10,15,8,1⟩,⟨3,13,11,2,7⟩,⟨6,4,9,14,5⟩⟩,
   ⟨true,0,⟨12,10,15,8,1⟩,⟨3,13,11,2,7⟩,⟨4,6,5,14,9⟩⟩]

def certificate (l : Label) (q : Matrix × Completion) :=
  (∀ x y, l.send x = l.send y → x=y) ∧
  ∀ x y, x ≠ y → read q.1 q.2 x y = table l.twist (l.send x) (l.send y)

instance (l : Label) (q : Matrix × Completion) : Decidable (certificate l q) := by
  unfold certificate
  infer_instance

set_option maxHeartbeats 3000000

lemma certified : ∀ i : Fin solutions.length,
    certificate (labels.get ⟨i,by exact i.2⟩) (solutions.get i) := by decide +kernel

lemma isomorphic {m : Matrix} {e : Completion} (h : (m,e) ∈ catalog) :
    Represented (read m e) := by
  rw [complete] at h
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp h
  have he := certified i
  rw [hi] at he
  let l := labels.get ⟨i,i.2⟩
  exact ⟨l.twist,⟨l.send,fun _ _ => he.1 _ _⟩,Equiv.refl _,he.2⟩

end Early.Ramsey.FKR.K16
