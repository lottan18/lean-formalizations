import FunctionFieldSarkozy.HayesData

/-! The polynomiality and degree of each nonprincipal Hayes L-function. -/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {ℓ n : ℕ} {r f : K[X]}

def descend (ν : AddChar (Classes r ℓ) ℂ) (y : Data r ℓ) :=
  if h : IsUnit y.1 then ν (Additive.ofMul h.unit,encode y.2) else 0

omit [Fintype K] in
theorem descend_project (ν : AddChar (Classes r ℓ) ℂ) (hl : ℓ ≤ n)
    (hf : f.Monic) (hd : f.natDegree = n) :
    dir ν f = descend ν (project r ℓ n f) := by
  have he : encode (digits ℓ n f) = leading ℓ hf := by
    apply encode_eq.mpr
    intro i
    rw [digits,coeff_reverse,hd,revAt_le (by omega)]
  by_cases h : IsUnit (AdjoinRoot.mk r f)
  · rw [dir,dif_pos ⟨hf,h⟩,descend,project]
    simp only [dif_pos h,he]
  · simp [dir,descend,project,h]

theorem descend_sum [Fintype (AdjoinRoot r)] {ν : AddChar (Classes r ℓ) ℂ} (hν : ν ≠ 1) :
    ∑ y, descend ν y = 0 := by
  let F := fun u : Classes r ℓ => (u.1.toMul.val,(coordinates K ℓ).symm u.2)
  have hi : Function.Injective F := by
    intro x y h
    exact Prod.ext (Additive.toMul.injective (Units.ext (congrArg Prod.fst h)))
      ((coordinates K ℓ).symm.injective (congrArg Prod.snd h))
  have ht : ∑ y ∈ univ.image F, descend ν y = ∑ y, descend ν y := by
    refine sum_subset (subset_univ _) ?_
    intro y _ hy
    unfold descend
    split
    next h =>
      exfalso
      exact hy (mem_image.mpr ⟨(Additive.ofMul h.unit,encode y.2),mem_univ _,
        Prod.ext rfl ((coordinates K ℓ).symm_apply_apply _)⟩)
    rfl
  rw [← ht,sum_image hi.injOn,← AddChar.sum_eq_zero_of_ne_one hν]
  refine sum_congr rfl fun x _ => ?_
  rw [descend,dif_pos x.1.toMul.isUnit]
  exact congrArg ν (Prod.ext (Additive.toMul.injective (Units.ext rfl)) ((coordinates K ℓ).apply_symm_apply x.2))

theorem conductor_pos (hr : r.Monic) {ν : AddChar (Classes r ℓ) ℂ} (hν : ν ≠ 1) :
    0 < ℓ+r.natDegree := by
  let _ := ringFinite hr
  by_contra! h
  have he : ℓ+r.natDegree = 0 := by omega
  have hc := classes_card_le hr ℓ
  rw [he,pow_zero] at hc
  let _ := Fintype.card_le_one_iff_subsingleton.mp hc
  apply hν
  ext x
  rw [Subsingleton.elim x 0,AddChar.map_zero_eq_one,AddChar.one_apply]

theorem weight_vanish (hr : r.Monic) {ν : AddChar (Classes r ℓ) ℂ} (hν : ν ≠ 1)
    (hd : ℓ+r.natDegree ≤ n) : weight ν n ∅ = 0 := by
  let _ := ringFinite hr
  have he := project_sum hr ((conductor_pos hr hν).trans_le hd) hd _ (descend_sum hν)
  rw [← he,weight]
  have hs : sift K n ∅ = level K n n := by simp [sift]
  rw [hs]
  refine sum_congr rfl fun f hf => ?_
  exact descend_project ν (by omega : ℓ ≤ n)
    (mem_filter.mp (mem_filter.mp hf).1).2 (mem_filter.mp hf).2

def L (ν : AddChar (Classes r ℓ) ℂ) : ℂ[X] :=
  ∑ k ∈ range (ℓ+r.natDegree), C (weight ν k ∅)*X^k

theorem L_coeff (hr : r.Monic) {ν : AddChar (Classes r ℓ) ℂ} (hν : ν ≠ 1) (n : ℕ) :
    (L ν).coeff n = weight ν n ∅ := by
  simp only [L,finsetSum_coeff,coeff_C_mul_X_pow]
  by_cases hn : n < ℓ+r.natDegree
  · simp [hn]
  · simp [hn,weight_vanish hr hν (le_of_not_gt hn)]

theorem L_degree (hr : r.Monic) {ν : AddChar (Classes r ℓ) ℂ} (hν : ν ≠ 1) :
    (L ν).natDegree + 1 ≤ ℓ+r.natDegree := by
  have hh := conductor_pos hr hν
  suffices (L ν).natDegree ≤ ℓ+r.natDegree-1 by omega
  rw [natDegree_le_iff_coeff_eq_zero]
  exact fun k hk => (L_coeff hr hν k).trans (weight_vanish hr hν (by omega))

theorem L_zero (hr : r.Monic) {ν : AddChar (Classes r ℓ) ℂ} (hν : ν ≠ 1) :
    (L ν).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero,L_coeff hr hν,weight_zero]
  simp

end
end FunctionFieldSarkozy.Paper.Hayes
