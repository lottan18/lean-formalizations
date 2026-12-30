import FunctionFieldSarkozy.GroupTail

/-! The case of Proposition 9.1 used in the upper bound. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Tail
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

theorem proposition_9_1 (h : ringChar K ≠ 2) : TripleTailBound K := by
  intro ε hε
  filter_upwards [lemma_9_2 K hε] with N hn
  intro ρ hρ
  rw [norm_sub_rev,difference h hρ]
  by_cases hh : (dropped N ρ).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hh,sum_empty,norm_zero]
    positivity
  obtain ⟨w,hw⟩ := hh
  have hr : Good (N/12) (denom ρ) := by
    have he := (mem_filter.mp hw).2.1
    rw [← he] at hρ ⊢
    exact freq_good w hρ
  let T := (dropped N ρ).image mods
  have ht (v) (hv : v ∈ dropped N ρ) : mods v ∈ T := mem_image_of_mem _ hv
  rw [← sum_fiberwise_of_maps_to ht]
  refine le_trans (norm_sum_le_of_le _ (fun p hp => grouped_bound h hp)) (hn _ T hr ?_)
  intro p hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  obtain ⟨he,hi⟩ := (mem_filter.mp hv).2
  rw [← he]
  exact ⟨valid_mods v,high hi⟩

theorem theorem_1_upper_of_hayes (h : ringChar K ≠ 2) (hf : TheoremF K) : Upper K :=
  theorem_1_upper_of_hayes_and_tail hf (proposition_9_1 h)

end
end FunctionFieldSarkozy.Paper
