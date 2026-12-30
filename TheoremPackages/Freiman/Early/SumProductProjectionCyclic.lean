import Early.SumProductProjectionAP

/-! # The common progression in the rank-one case

A common slope with a nonzero integer valuation places all the
logarithms in a cyclic group. The subgroup of rational logarithms
in this group is cyclic too. Taking its positive generator implements
the gcd step and ensures that the ratio obtained is rational. -/

noncomputable section
open Finset
open scoped Pointwise
namespace Early.SumProduct
namespace Projection
variable {A : Finset ℕ} {m a : ℕ} {x y d : ℝ}

theorem positive_generator (hd : x ∈ AddSubgroup.zmultiples d)
    (hx : x ∈ ratLogs) (hp : 0 < x) :
    ∃ e : ℝ, 0 < e ∧ e ∈ ratLogs ∧
      ∀ z ∈ ratLogs, z ∈ AddSubgroup.zmultiples d → z ∈ AddSubgroup.zmultiples e := by
  let G := ratLogs ⊓ AddSubgroup.zmultiples d
  have hg : G ≤ AddSubgroup.zmultiples d := inf_le_right
  obtain ⟨g,hg'⟩ := G.isAddCyclic_iff_exists_zmultiples_eq_top.mp
    (AddSubgroup.isAddCyclic_of_le hg)
  have he : AddSubgroup.zmultiples |g| = G := by
    rcases le_or_gt 0 g with h|h
    · rw [abs_of_nonneg h,hg']
    · rw [abs_of_neg h,AddSubgroup.zmultiples_neg,hg']
  have hne : g ≠ 0 := by
    intro h
    have ht : x ∈ AddSubgroup.zmultiples g := by rw [hg']; exact ⟨hx,hd⟩
    obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
    rw [h,smul_zero] at hn
    exact hp.ne hn
  have hmem : |g| ∈ G := by rw [← he]; exact AddSubgroup.mem_zmultiples _
  refine ⟨|g|,abs_pos.mpr hne,hmem.1,?_⟩
  intro z hz hz'
  rw [he]
  exact ⟨hz,hz'⟩

theorem nonneg_multiple (hd : 0 < d) (hx : 0 ≤ x)
    (hz : x ∈ AddSubgroup.zmultiples d) : ∃ n : ℕ, (n:ℝ)*d = x := by
  obtain ⟨a,ha⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  rw [zsmul_eq_mul] at ha
  have h : (0:ℝ) ≤ (a:ℝ) := by
    apply le_of_mul_le_mul_right _ hd
    rw [zero_mul,ha]
    exact hx
  have ha' : 0 ≤ a := by exact_mod_cast h
  refine ⟨a.toNat,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg ha',ha]

theorem oneGP_of_cyclic (hm : 0 < m) (hp : ∀ a ∈ A, 0 < a)
    (hmin : ∀ a ∈ A, m ≤ a) (hx : x ∈ logs m A) (hpos : 0 < x)
    (hd : ∀ z ∈ logs m A, z ∈ AddSubgroup.zmultiples d) : OneGP A := by
  obtain ⟨e,he,he',hg⟩ := positive_generator (hd x hx) (logs_mem hm hp hx) hpos
  have hstep (a : ℕ) (ha : a ∈ A) : ∃ i : ℕ, (i:ℝ) * e = logAt m a :=
    nonneg_multiple he (logAt_nonneg hm (hmin a ha))
      (hg _ (logAt_mem hm (hp a ha)) (hd _ (mem_image_of_mem _ ha)))
  choose! i hi using hstep
  obtain ⟨n,hn⟩ := exists_nat_subset_range (A.image i)
  refine ⟨unlog m 0,expQ e,unlog_pos hm ratLogs.zero_mem,expQ_gt_one he' he,n,?_⟩
  rw [← unlog_image hm hp,← unlog_seg m ratLogs.zero_mem he']
  apply image_mono
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨i a,hn (mem_image_of_mem _ ha),by rw [zero_add,hi a ha]⟩

end Projection
end Early.SumProduct
