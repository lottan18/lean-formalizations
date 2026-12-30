import Early.Ramsey62K16Rows

/-! Enumeration of the three off-diagonal blocks.
A, B, C are the neighborhoods in colors 0, 1, 2. The edges within
them are colored (cycle, diagonal) = (2,1), (2,0), (1,0).
We start B and C with the two entries joined to A₀ by color 0.
The first search lists the A × B block. The second attaches the
vertices of C, testing all remaining triangles. -/
open Finset
namespace Early.Ramsey.FKR.K16

variable {α : Type}

/-- Enumerate five rows, checking the cycle and the diagonals
against previously selected rows. -/
def paths (L : I → List α) (fit : D → α → α → Bool) (j k : D) : List (Five α) :=
  (L 0).flatMap fun a =>
  ((L 1).filter (fit j a)).flatMap fun b =>
  ((L 2).filter fun c => fit k a c && fit j b c).flatMap fun c =>
  ((L 3).filter fun d => fit k a d && fit k b d && fit j c d).flatMap fun d =>
  ((L 4).filter fun e => fit j a e && fit k b e && fit k c e && fit j d e).map
    fun e => ⟨a,b,c,d,e⟩

lemma mem_paths {L : I → List α} {fit : D → α → α → Bool} {j k : D} {v : I → α}
    (hw : ∀ i, v i ∈ L i)
    (hf : ∀ i t, i ≠ t → fit (edge j k i t) (v i) (v t) = true) :
    tab v ∈ paths L fit j k := by
  unfold paths
  refine List.mem_flatMap.mpr ⟨v 0,hw 0,List.mem_flatMap.mpr ⟨v 1,
    List.mem_filter.mpr ⟨hw 1,hf 0 1 (by decide)⟩,List.mem_flatMap.mpr ⟨v 2,
    List.mem_filter.mpr ⟨hw 2,?_⟩,List.mem_flatMap.mpr ⟨v 3,
    List.mem_filter.mpr ⟨hw 3,?_⟩,List.mem_map.mpr ⟨v 4,
    List.mem_filter.mpr ⟨hw 4,?_⟩,rfl⟩⟩⟩⟩⟩
  · exact Bool.and_eq_true_iff.mpr ⟨hf 0 2 (by decide),hf 1 2 (by decide)⟩
  · simp only [Bool.and_eq_true]
    exact ⟨⟨hf 0 3 (by decide),hf 1 3 (by decide)⟩,hf 2 3 (by decide)⟩
  · simp only [Bool.and_eq_true]
    exact ⟨⟨⟨hf 0 4 (by decide),hf 1 4 (by decide)⟩,hf 2 4 (by decide)⟩,hf 3 4 (by decide)⟩

def fiveTest (f : I → Bool) := f 0 && f 1 && f 2 && f 3 && f 4

lemma five_true {f : I → Bool} (h : ∀ i, f i = true) : fiveTest f = true := by
  simp [fiveTest,h]

def safe (z : D) (u v : Word) : Bool :=
  fiveTest fun i => !(u.get i == z && v.get i == z)

def twice (z : D) (w : Word) : Bool :=
  ((if w.a=z then 1 else 0) + (if w.b=z then 1 else 0) + (if w.c=z then 1 else 0) +
    (if w.d=z then 1 else 0) + (if w.e=z then 1 else 0) : ℕ) == 2

lemma two_true : ∀ a b c d e : D, (univ.filter fun i => (⟨a,b,c,d,e⟩ : Word).get i=1).card=2 →
    twice 1 ⟨a,b,c,d,e⟩ = true := by decide +kernel

def firstRows (i : I) : List Word :=
  if i=0 then rowsAB.filter fun w => w.a == 0 && w.b == 0 else rowsAB

def matrices : List Matrix :=
  (paths firstRows safe 2 1).filter fun m =>
    fiveTest fun j => twice 1 (tab fun i => (m.get i).get j)

def cross (m : Matrix) (a b : Word) : Bool :=
  fiveTest fun i => safe (a.get i) (m.get i) b

def choices (m : Matrix) : List Duo :=
  rowsCA.flatMap fun a => ((rowsCB.filter (cross m a)).map fun b => (a,b))

def secondRows (m : Matrix) (i : I) : List Duo :=
  if i.val<2 then (choices m).filter fun w => w.1.a == 0 else choices m

def both (z : D) (u v : Duo) : Bool := safe z u.1 v.1 && safe z u.2 v.2

def completions (m : Matrix) : List Completion := paths (secondRows m) both 1 0

def extend (m : Matrix) : List (Matrix × Completion) := (completions m).map (m,·)

def catalog := matrices.flatMap extend

end Early.Ramsey.FKR.K16
