import SchurLike.Induction

/-! Hegde, Lott, Petridis and Ponagandla, arXiv:2608.03661v1, final remark.

Here is the bookkeeping for the first step in the proof of Proposition 4.
Start the order at the chosen vertex v, continuing from the last vertex
back to the first. Thus every first step is forward. A walk ending below v
in the old order has exactly one more backward step in the old order.
We keep the old walk sets and shift their index at precisely those endpoints.
The colors of the edges do not change. -/
noncomputable section
open Finset
open scoped Classical
namespace SchurLike.Refined
variable {r N m : ℕ} (φ : ℕ → Fin r) {H : Finset ℕ} {v i j : ℕ} {c : Fin r}

def index (v x j : ℕ) := if x < v then j+1 else j

def layer (H : Finset ℕ) (v : ℕ) (c : Fin r) (i j : ℕ) :=
  H.filter fun x => x ∈ Z φ H v c i (index v x j)

theorem layer_subset : layer φ H v c i j ⊆ H := filter_subset _ _

theorem layer_color (hv : v ∈ H) (hi : 1 ≤ i) (x : ℕ) (hx : x ∈ layer φ H v c i j) :
    c ∈ colors φ H x :=
  (mem_colors φ).mpr (Z_incident φ hv hi (mem_filter.mp hx).2)

/-- The two halves of the first neighborhood now belong to one set. -/
theorem first_layer : neighbors φ H c {v} ⊆ layer φ H v c 1 0 := by
  intro y hy
  obtain ⟨hyH,x,hx,hxy⟩ := mem_filter.mp hy
  obtain rfl := mem_singleton.mp hx
  refine mem_filter.mpr ⟨hyH,?_⟩
  rcases hxy with h|h
  · rw [index,if_neg h.1.not_gt,Z]
    exact mem_filter.mpr ⟨hyH,Or.inl ⟨x,by simp,h⟩⟩
  · rw [index,if_pos h.1,Z]
    exact mem_filter.mpr ⟨hyH,Or.inr ⟨0,rfl,x,by simp,h⟩⟩

/-- Lemma 2 in the cyclic order. In the mixed case the endpoint with
the extra backward step is the smaller of the two in the original order. -/
theorem independent (hH : H ⊆ Icc 1 (N+1)) (hv : v ∈ H)
    (hfree : ¬ Solution φ N m) (hi : i ≤ m) :
    Independent φ c (layer φ H v c i j) := by
  have hstep (x : ℕ) (hx : x ∈ layer φ H v c i j)
      (y : ℕ) (hy : y ∈ layer φ H v c i j) (h : step φ c x y) : False := by
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    by_cases he : index v x j = index v y j
    · rw [he] at hx'
      exact lemma_2 φ hH hv hfree hi _ hx' _ hy' (Or.inl h)
    have hxy := h.1
    have hidx : index v x j = index v y j + 1 := by
      unfold index at *
      split_ifs at * <;> omega
    obtain ⟨p,n,hp,hn,hp',hn',ht⟩ := equation_3 φ hH hv hx'
    obtain ⟨q,l,hq,hl,hq',hl',hu⟩ := equation_3 φ hH hv hy'
    have hg := step_good φ (hH hy) (hH hx) h
    refine hfree (Solution.raise φ ?_ hi)
    refine ⟨c,q++n,(y-x)::(p++l),by simp only [List.length_append]; omega,
      by simp only [List.length_cons,List.length_append]; omega,
      fun a ha => (List.mem_append.mp ha).elim (hq' _) (hn' _),?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hg
      exact (List.mem_append.mp ha).elim (hp' _) (hl' _)
    · simp only [List.sum_cons,List.sum_append]
      omega
  intro x hx y hy h
  exact h.elim (hstep x hx y hy) (hstep y hy x hx)

/-- Lemma 3 still has two successor sets at every subsequent step. -/
theorem next_layer : neighbors φ H c (layer φ H v c i j) ⊆
    layer φ H v c (i+1) j ∪ layer φ H v c (i+1) (j+1) := by
  intro y hy
  obtain ⟨hy,x,hx,he⟩ := mem_filter.mp hy
  have hx' := (mem_filter.mp hx).2
  have go (a : ℕ) (ha : y ∈ Z φ H v c (i+1) a)
      (h : a = index v y j ∨ a = index v y (j+1)) :
      y ∈ layer φ H v c (i+1) j ∪ layer φ H v c (i+1) (j+1) := by
    rcases h with rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,ha⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy,ha⟩)
  rcases he with h|h
  · apply go (index v x j)
    · rw [Z]
      exact mem_filter.mpr ⟨hy,Or.inl ⟨x,hx',h⟩⟩
    · have := h.1
      unfold index
      split_ifs <;> omega
  · apply go (index v x j + 1)
    · rw [Z]
      exact mem_filter.mpr ⟨hy,Or.inr ⟨_,rfl,x,hx',h⟩⟩
    · have := h.1
      unfold index
      split_ifs <;> omega

end SchurLike.Refined
