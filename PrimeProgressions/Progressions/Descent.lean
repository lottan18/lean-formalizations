import Progressions.Pivot
open Polynomial Finset
noncomputable section
namespace Progressions.PET
open scoped Classical
variable {ι : Type} {n D : ℕ}

theorem descend (D n : ℕ) (s : Finset ι) (p : ι → Polynomial R) (a : ι × Bool)
    (ha : a ∈ live s p) (hm : ∀ b ∈ live s p, (copies n p a).natDegree ≤ (copies n p b).natDegree)
    (hu : (copies n p a).natDegree ≤ D) :
    WeightLT D (rank D (live s p) (based (copies n p) a)) (rank D s p) := by
  let j := (copies n p a).natDegree
  have hj : 0 < j := by unfold j; rw [copies_deg]; exact (mem_filter.mp (mem_product.mp ha).1).2
  have hu' : j ≤ D := hu
  let i : Fin D := ⟨D-j,by omega⟩
  have he : D-i.val = j := Nat.sub_sub_self hu'
  refine ⟨i,?_,?_⟩
  · intro k hk
    have hl : j < D-k.val := by change k.val < D-j at hk;omega
    unfold rank
    rw [higher _ _ _ _ hl,copy_levels _ _ _ (hj.trans hl)]
  unfold rank
  rw [he,← copy_levels (n:=n) s p j hj]
  exact fewer _ _ _ ha hm hj

def fuel (D : ℕ) (s : Finset ι) (p : ι → Polynomial R) :=
  potential (fun x => 2*x) (s.card,rank D s p)

theorem live_le (s : Finset ι) (p : ι → Polynomial R) : (live s p).card ≤ 2*s.card := by
  rw [live,card_product,card_univ,Fintype.card_bool,mul_comm]
  exact Nat.mul_le_mul_left _ (card_filter_le _ _)

theorem fuel_drop (D n : ℕ) (s : Finset ι) (p : ι → Polynomial R) (a : ι × Bool)
    (ha : a ∈ live s p) (hm : ∀ b ∈ live s p, (copies n p a).natDegree ≤ (copies n p b).natDegree)
    (hu : (copies n p a).natDegree ≤ D) :
    fuel D (live s p) (based (copies n p) a) < fuel D s p := by
  apply potential_child_lt
  apply (mem_children _ _ _).mpr
  exact ⟨live_le s p,fun i => (rank_le _ _ _ i).trans (live_le s p),descend D n s p a ha hm hu⟩

/-- Choose an extreme initial pivot (farthest from the root).
The new relative system has a root of maximal degree. -/
theorem normalize (s : Finset ι) (p : ι → Polynomial R) (r a : ι) (h : Extreme s p r a)
    (b : ι) (hb : b ∈ s) : (based p a b).natDegree ≤ (based p a r).natDegree := by
  have he : p b - p a = (p r - p a) - (p r - p b) := by abel
  unfold based
  rw [he]
  exact (natDegree_sub_le _ _).trans (max_le le_rfl (h.2 b hb))

def Maximal (s : Finset ι) (p : ι → Polynomial R) (r : ι) (D : ℕ) :=
  r ∈ s ∧ (p r).natDegree ≤ D ∧ ∀ b ∈ s, (p b).natDegree ≤ (p r).natDegree

theorem descent (n : ℕ) (s : Finset ι) (p : ι → Polynomial R) (r : ι)
    (h : Maximal s p r D) (hn : 1 < (p r).natDegree) :
    ∃ a ∈ live s p, Maximal (live s p) (based (copies n p) a) (r,false) D ∧
      fuel D (live s p) (based (copies n p) a) < fuel D s p := by
  have hr : (r,false) ∈ live s p :=
    mem_product.mpr ⟨mem_filter.mpr ⟨h.1,by dsimp;omega⟩,mem_univ _⟩
  have ht (b) (hb : b ∈ live s p) : (copies n p b).natDegree ≤ (copies n p (r,false)).natDegree := by
    rw [copies_deg,copies_deg]
    exact h.2.2 _ (mem_filter.mp (mem_product.mp hb).1).1
  obtain ⟨a,he,hm⟩ := choose _ _ _ hr ht
  have hu : (copies n p (r,false)).natDegree ≤ D := by rw [copies_deg];exact h.2.1
  have ha := (ht a he.1).trans hu
  refine ⟨a,he.1,⟨hr,?_,normalize _ _ _ _ he⟩,fuel_drop _ _ _ _ _ he.1 hm ha⟩
  exact (natDegree_sub_le _ _).trans (max_le hu ha)

end Progressions.PET
