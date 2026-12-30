import Progressions.Gowers
open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Terminal
open GCS
variable {I J Z : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype Z]

def corners (S : Finset I) : Finset (Bits I) :=
  univ.filter fun v => ∀ j, j ∉ S → v j = false

@[simp] theorem mem {S : Finset I} {v : Bits I} :
    v ∈ corners S ↔ ∀ j, j ∉ S → v j = false := by simp [corners]

theorem grow (S : Finset I) (i : I) (hi : i ∉ S) :
    corners (insert i S) = corners S ∪ (corners S).image (GCS.flip i) := by
  ext v
  rw [mem,mem_union,mem_image]
  constructor
  · intro hv
    cases h : v i with
    | false =>
      left
      apply mem.mpr
      intro j hj
      by_cases he : j = i
      · exact he.symm ▸ h
      exact hv j (by simp [hj,he])
    | true =>
      right
      refine ⟨GCS.flip i v,mem.mpr ?_,?_⟩
      · intro j hj
        by_cases he : j = i
        · simp [he,GCS.flip,h]
        · simpa [GCS.flip,he] using hv j (by simp [hj,he])
      · funext j
        by_cases he : j = i <;> simp [he,GCS.flip]
  · intro hv j hj
    simp only [mem_insert,not_or] at hj
    rcases hv with hv|⟨u,hu,rfl⟩
    · exact mem.mp hv j hj.2
    simpa [GCS.flip,hj.1] using mem.mp hu j hj.2

theorem separate (S : Finset I) (i : I) (hi : i ∉ S) :
    Disjoint (corners S) ((corners S).image (GCS.flip i)) := by
  rw [disjoint_left]
  intro v hv h
  obtain ⟨v',hv',rfl⟩ := mem_image.mp h
  simpa [GCS.flip,mem.mp hv' i hi] using mem.mp hv i hi

abbrev Form (I J Z : Type*) := Z → (I → J) → ℝ
abbrev Env (I J Z : Type*) := Samples I J × Z
abbrev RestEnv (i : I) (J Z : Type*) := Rest i (Bool → J) × Z

def block (S : Finset I) (F : Form I J Z) (p : Env I J Z) :=
  ∏ v ∈ corners S, F p.2 (val p.1 v)

def plug (i : I) (p : RestEnv i J Z) (y : J) : Env I J Z :=
  (splice i (fun _ => y) p.1,p.2)

def branch (S : Finset I) (i : I) (F : Form I J Z) (p : RestEnv i J Z) (y : J) :=
  block S F (plug i p y)

theorem before (S : Finset I) (i : I) (hi : i ∉ S)
    (F : Form I J Z) (p : RestEnv i J Z) (y : J × J) :
    block S F (splitEquiv i (p,y)) = branch S i F p y.1 := by
  apply prod_congr rfl
  intro v hv
  change F p.2 _ = F p.2 _
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [GCS.val,splitEquiv,plug,at_splice,mem.mp hv i hi,Equiv.boolArrowEquivProd]
  simp [GCS.val,splitEquiv,plug,off_splice,h]

theorem after (S : Finset I) (i : I) (hi : i ∉ S)
    (F : Form I J Z) (p : RestEnv i J Z) (y : J × J) :
    block (insert i S) F (splitEquiv i (p,y)) =
      branch S i F p y.1 * branch S i F p y.2 := by
  rw [← before S i hi F p y]
  unfold block
  rw [grow S i hi,prod_union (separate S i hi),prod_image (GCS.flip i).injective.injOn]
  congr 1
  apply prod_congr rfl
  intro v hv
  change F p.2 _ = F p.2 _
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [GCS.val,splitEquiv,plug,GCS.flip,at_splice,mem.mp hv i hi,Equiv.boolArrowEquivProd]
  simp [GCS.val,splitEquiv,plug,off_splice,h,GCS.flip]

end Progressions.Terminal
