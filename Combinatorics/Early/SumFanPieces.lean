import Early.SumFanRows

/-! Count one ray and the open cone between consecutive rays. -/
open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Fan
namespace Rows
variable {B : Finset ℝ} {v : ℝ → ℝ} {n : ℕ} (R : Rows v B n)
variable {i j : ℕ} {x y : ℝ}

def axis (i : ℕ) := R.row i ∪ (R.row i + R.row i)
def gap (i : ℕ) := R.row i + R.row (i+1)
def axes := (range (n+1)).biUnion R.axis
def gaps := (range n).biUnion R.gap

theorem axis_spec (hi : i ≤ n) (hx : x ∈ R.axis i) :
    0 < x ∧ v x = R.slope i * x := by
  rcases mem_union.mp hx with hx|hx
  · exact ⟨R.positive hi hx,R.val hi hx⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
  refine ⟨add_pos (R.positive hi ha) (R.positive hi hb),?_⟩
  rw [R.add _ (R.sub hi ha) _ (R.sub hi hb),R.val hi ha,R.val hi hb,mul_add]

theorem gap_spec (hi : i < n) (hx : x ∈ R.gap i) :
    0 < x ∧ R.slope i * x < v x ∧ v x < R.slope (i+1) * x := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
  exact ⟨add_pos (R.positive hi.le ha) (R.positive hi hb),R.next hi ha hb⟩

theorem card_gap (hi : i < n) : (R.gap i).card = (R.row i).card * (R.row (i+1)).card := by
  unfold gap
  rw [← card_product]
  change (image₂ (· + ·) (R.row i) (R.row (i+1))).card = _
  unfold image₂
  apply card_image_iff.mpr
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  change a + b = c + d at h
  have he := congrArg v h
  rw [R.add _ (R.sub hi.le ha) _ (R.sub hi hb),R.add _ (R.sub hi.le hc) _ (R.sub hi hd),
    R.val hi.le ha,R.val hi hb,R.val hi.le hc,R.val hi hd] at he
  have ht := R.lt (Nat.lt_succ_self i) hi
  have hac : a = c := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (R.slope (i+1) - R.slope i) * (a-c) = 0 by
      linarith [congrArg (R.slope (i+1) * ·) h])).resolve_left (sub_ne_zero.mpr ht.ne')
  exact Prod.ext hac (show b = d by linarith)

def high (i : ℕ) := if h : i ≤ n then (R.row i).max' (R.full i h) else 0
def low (i : ℕ) := if h : i ≤ n then (R.row i).min' (R.full i h) else 0

theorem high_mem (hi : i ≤ n) : R.high i ∈ R.row i := by
  rw [high,dif_pos hi]; exact max'_mem _ _
theorem low_mem (hi : i ≤ n) : R.low i ∈ R.row i := by
  rw [low,dif_pos hi]; exact min'_mem _ _
theorem le_high (hi : i ≤ n) (hx : x ∈ R.row i) : x ≤ R.high i := by
  rw [high,dif_pos hi]; exact le_max' _ _ hx
theorem low_le (hi : i ≤ n) (hx : x ∈ R.row i) : R.low i ≤ x := by
  rw [low,dif_pos hi]; exact min'_le _ _ hx

def edge (i : ℕ) := R.row i ∪ (R.row i).image (R.high i + ·)

theorem edge_subset (hi : i ≤ n) : R.edge i ⊆ R.axis i := by
  apply union_subset_union (Subset.refl _)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_add.mpr ⟨_,R.high_mem hi,y,hy,rfl⟩

theorem card_edge (hi : i ≤ n) : (R.edge i).card = 2 * (R.row i).card := by
  have hd : Disjoint (R.row i) ((R.row i).image (R.high i + ·)) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    exact (not_lt.mpr (R.le_high hi hx)) (lt_add_of_pos_right _ (R.positive hi hy))
  rw [edge,card_union_of_disjoint hd,card_image_of_injective _ (add_right_injective _),two_mul]

theorem card_axis (hi : i ≤ n) : 2 * (R.row i).card ≤ (R.axis i).card :=
  (R.card_edge hi).symm.trans_le (card_le_card (R.edge_subset hi))

end Rows
end Early.SumProduct.Fan
end
