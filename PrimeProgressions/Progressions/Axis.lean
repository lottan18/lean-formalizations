import Progressions.Dual

/-! Products of the rerooted tests are a single cube with possibly nonconstant
functions on the coordinate axes and the constant one elsewhere. -/
open Finset PrimeLattice.IndependentBases PrimeLattice.BoxDuals
open PrimeLattice.CoherentDensification
noncomputable section
namespace Progressions.Axis
variable {I X G V T : Type*} [Fintype I] [DecidableEq I] [Fintype X]
  [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype G] [Fintype T]

theorem prod_average (f : I → X → ℝ) :
    (∏ i, average (f i)) = average (fun t : I → X => ∏ i, f i (t i)) := by
  simp only [average,prod_div_distrib,Fintype.prod_sum,prod_const,card_univ,
    Fintype.card_fun,Nat.cast_pow]

def base (v : V) (I : Type*) : I → V := fun _ => v
def tag (v : V) (i : I) (u : V) := Function.update (base v I) i u
def line (v : V) (i : I) := (univ.erase v).image (tag v i)

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem tag_inj (v : V) (i : I) : Function.Injective (tag v i) := by
  intro a b h
  simpa [tag] using congrFun h i

theorem base_notMem (v : V) (i : I) : base v I ∉ line v i := by
  intro h
  obtain ⟨u,hu,he⟩ := mem_image.mp h
  exact (mem_erase.mp hu).1 (by simpa [tag,base] using congrFun he i)

def groupShift (s : T → V → G) (t : I → T) (u : I → V) := ∑ i, s (t i) (u i)

omit [Fintype V] [DecidableEq V] [Fintype G] [Fintype T] in
theorem shift_tag (v : V) (s : T → V → G) (t : I → T) (i : I) (u : V) :
    groupShift s t (tag v i u) - groupShift s t (base v I) =
      s (t i) u - s (t i) v := by
  unfold groupShift
  rw [← sum_sub_distrib,sum_eq_single i]
  · simp [tag,base]
  · intro j _ hj
    simp [tag,hj]
  · simp

def tuple (v : V) (f : G → ℝ) (F : I → V → G → ℝ) (u : I → V) (x : G) :=
  (if u = base v I then f x else 1) *
    ∏ i, if u ∈ line v i then F i (u i) x else 1

omit [Fintype G] [AddCommGroup G] in
theorem tuple_base (v : V) (f : G → ℝ) (F : I → V → G → ℝ) :
    tuple v f F (base v I) = f := by
  ext x
  simp [tuple,base_notMem]

omit [Fintype G] [AddCommGroup G] in
theorem tuple_bound (v : V) (f : G → ℝ) (F : I → V → G → ℝ)
    (hf : ∀ i u, u ≠ v → ∀ x, |F i u x| ≤ 1)
    (u : I → V) (hu : u ≠ base v I) (x : G) : |tuple v f F u x| ≤ 1 := by
  simp only [tuple,if_neg hu,one_mul,abs_prod]
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro i _
  split
  · next h =>
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact hf i _ (by simpa [tag] using (mem_erase.mp ha).1) _
  · exact le_of_eq (abs_one)

omit [Fintype G] [Fintype T] in
theorem axis_product (v : V) (s : T → V → G) (F : I → V → G → ℝ)
    (t : I → T) (i : I) (x : G) :
    (∏ u : I → V, if u ∈ line v i then
      F i (u i) (x + (groupShift s t u - groupShift s t (base v I))) else 1) =
      ∏ a ∈ univ.erase v, F i a (x + (s (t i) a - s (t i) v)) := by
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,line,prod_image (tag_inj v i).injOn]
  exact prod_congr rfl fun u _ => by rw [shift_tag]; simp [tag]

omit [Fintype G] [Fintype T] in
theorem tuple_product (v : V) (s : T → V → G) (f : G → ℝ) (F : I → V → G → ℝ)
    (t : I → T) (x : G) :
    (∏ u, tuple v f F u (x + (groupShift s t u - groupShift s t (base v I)))) =
      f x * ∏ i, ∏ a ∈ univ.erase v, F i a (x + (s (t i) a - s (t i) v)) := by
  unfold tuple
  rw [prod_mul_distrib,prod_comm (s:=univ (α:=I → V)) (t:=univ (α:=I))]
  simp only [axis_product,prod_ite_eq',mem_univ,if_true,sub_self,add_zero]

end Progressions.Axis
