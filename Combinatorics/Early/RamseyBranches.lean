import Early.RamseyPaths

/-! Each path to a prescribed branch has a unique first step, except
for the empty path. This supplies the counts used in §§4 and 5. -/
noncomputable section
open Finset
namespace Early.Ramsey
variable {r : ℕ}

def Branches (F G : State r → ℝ) : Prop :=
  ∀ x, F x = (∑ i ∈ active x, F (down x i)) + G x

lemma Branches.point (b : State r) (a : ℝ) :
    Branches (fun x => a * ways x b) (fun x => if b = x then a else 0) := by
  intro x
  dsimp only
  rw [ways_step,mul_add,mul_sum]
  split <;> simp

lemma Branches.sum {ι : Type*} (s : Finset ι) {F G : ι → State r → ℝ}
    (h : ∀ i ∈ s, Branches (F i) (G i)) :
    Branches (fun x => ∑ i ∈ s, F i x) (fun x => ∑ i ∈ s, G i x) := by
  intro x
  dsimp only
  rw [sum_congr rfl (fun i hi => h i hi x),sum_add_distrib,sum_comm]

end Early.Ramsey
