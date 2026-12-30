import Early.SumProductProjectionLog
import Mathlib.Tactic.Choose

/-! # Returning from a pair of arithmetic progressions

At least one of the progressions has two consecutive terms, so
their common step is itself the logarithm of a rational number.
Exponentiation then preserves both lengths and disjointness. -/

noncomputable section
open Finset
open scoped Pointwise
namespace Early.SumProduct
namespace Projection
variable {A : Finset ℕ} {m a : ℕ} {x y d : ℝ}

theorem unlog_pos (hm : 0 < m) (hx : x ∈ ratLogs) : 0 < unlog m x :=
  mul_pos (by positivity) (expQ_pos hx)

theorem unlog_seg (m : ℕ) (hx : x ∈ ratLogs) (hd : d ∈ ratLogs) (n : ℕ) :
    (seg x d n).image (unlog m) = gp (unlog m x) (expQ d) n := by
  rw [seg,image_image,gp]
  apply image_congr
  intro i _
  have hi : (i:ℝ) * d ∈ ratLogs := by
    rw [← nsmul_eq_mul]
    exact ratLogs.nsmul_mem hd _
  have ht : expQ ((i:ℝ)*d) = expQ d ^ i := by
    apply Rat.cast_injective (α:=ℝ)
    rw [cast_expQ hi,Rat.cast_pow,cast_expQ hd,Real.exp_nat_mul]
  rw [Function.comp_apply,unlog,unlog,expQ_add hx hi,ht,← mul_assoc]

theorem seg_base {n : ℕ} (hn : 0 < n) (h : ∀ z ∈ seg x d n, z ∈ ratLogs) :
    x ∈ ratLogs := by
  apply h
  exact mem_image.mpr ⟨0,mem_range.mpr hn,by simp⟩

theorem seg_delta {n : ℕ} (hn : 1 < n) (h : ∀ z ∈ seg x d n, z ∈ ratLogs) :
    d ∈ ratLogs := by
  have hx := seg_base (by omega : 0 < n) h
  have hy : x + d ∈ ratLogs := h _ (mem_image.mpr ⟨1,mem_range.mpr hn,by simp⟩)
  simpa using ratLogs.sub_mem hy hx

theorem twoGP_of_twoAP (hm : 0 < m) (hp : ∀ a ∈ A, 0 < a) (hk : 3 ≤ A.card)
    (h : TwoAP (logs m A)) : TwoGP A := by
  obtain ⟨x,y,d,hd,l,n,hl,hn,hdj,he⟩ := h
  have hL (z) (hz : z ∈ seg x d l) : z ∈ ratLogs :=
    logs_mem hm hp (by rw [he]; exact mem_union_left _ hz)
  have hR (z) (hz : z ∈ seg y d n) : z ∈ ratLogs :=
    logs_mem hm hp (by rw [he]; exact mem_union_right _ hz)
  have hx := seg_base hl hL
  have hy := seg_base hn hR
  have hc : d ∈ ratLogs := by
    by_cases ht : 1 < l
    · exact seg_delta ht hL
    have hs : 3 ≤ l + n := by
      rw [← logs_card hm hp,he,card_union_of_disjoint hdj] at hk
      exact hk.trans (Nat.add_le_add (card_image_le.trans_eq (card_range l))
        (card_image_le.trans_eq (card_range n)))
    exact seg_delta (by omega : 1 < n) hR
  refine ⟨unlog m x,unlog m y,expQ d,unlog_pos hm hx,unlog_pos hm hy,
    expQ_gt_one hc hd,l,n,hl,hn,?_,?_⟩
  · rw [← unlog_seg m hx hc,← unlog_seg m hy hc]
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,hvu⟩ := mem_image.mp hz'
    have h := unlog_inj hm (hR _ hv) (hL _ hu) hvu
    exact disjoint_left.mp hdj hu (h ▸ hv)
  · rw [← unlog_image hm hp,he,image_union,unlog_seg m hx hc,unlog_seg m hy hc]

end Projection
end Early.SumProduct
