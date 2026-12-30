import Early.RamseyFormula
import Early.RamseyCount

/-! The diagonal specialization of Theorem 3.4. Here d = k−2, and
m ranges from 1 through d so that the terminal value is m+2. -/
noncomputable section
open Finset
namespace Early.Ramsey
variable {r d m : ℕ} {i j : Fin r}

def terminalPaths (r d m : ℕ) :=
  fact (r*d-m-1) / (fact d^(r-2) * (fact (d-1) * fact (d-m)))

lemma size_tip (hji : j ≠ i) (hm : 0 < m) : size (tip i j m) = m+1 := by
  rw [← sum_active,tip_active hji hm,sum_pair hji.symm]
  simp [tip,hji,add_comm]

lemma ways_tip (hji : j ≠ i) (hm : m ∈ Icc 1 d) :
    ways (diag r d) (tip i j m) = terminalPaths r d m := by
  obtain ⟨hm,hd⟩ := mem_Icc.mp hm
  have ht : tip i j m ≤ diag r d := by
    intro l
    rw [diag_apply]
    unfold tip
    split_ifs
    · exact hm.trans hd
    · exact hd
    exact Nat.zero_le d
  let f (l : Fin r) := fact ((diag r d - tip i j m) l)
  have he (l) (hl : l ∈ univ \ ({i,j} : Finset (Fin r))) : f l = fact d := by
    have hu := (mem_sdiff.mp hl).2
    simp only [mem_insert,mem_singleton,not_or] at hu
    simp [f,tip,hu.1,hu.2]
  have hg : denom (diag r d-tip i j m) =
      fact d^(r-2) * (fact (d-1) * fact (d-m)) := by
    change (∏ i, f i) = _
    rw [← prod_sdiff (subset_univ ({i,j} : Finset (Fin r))),prod_congr rfl he,prod_const,
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair hji.symm,
      prod_pair hji.symm]
    simp [f,tip,hji]
  rw [ways,if_pos ht,C,size_diff ht,size_diag,size_tip hji hm,Nat.sub_add_eq,hg]
  rfl

theorem theorem_3_4_diagonal (hr : 2 ≤ r) (hd : 1 ≤ d) :
    mainTerm (diag r d) =
      (r:ℝ)*(r-1:ℕ)*∑ m ∈ Icc 1 d, ((m:ℝ)+2)*terminalPaths r d m := by
  have ha : 2 ≤ (active (diag r d)).card := by simpa [active_diag _ hd] using hr
  rw [theorem_3_4 _ ha (fun _ => le_rfl),formula]
  have he (i : Fin r) (_ : i ∈ univ) :
      (∑ j ∈ univ.erase i, ∑ m ∈ Icc 1 d, ((m:ℝ)+2)*ways (diag r d) (tip i j m)) =
      ((r-1:ℕ):ℝ) * ∑ m ∈ Icc 1 d, ((m:ℝ)+2)*terminalPaths r d m := by
    have hh (j) (hj : j ∈ univ.erase i) :
        (∑ m ∈ Icc 1 d, ((m:ℝ)+2)*ways (diag r d) (tip i j m)) =
        ∑ m ∈ Icc 1 d, ((m:ℝ)+2)*terminalPaths r d m :=
      sum_congr rfl fun m hm => by rw [ways_tip (mem_erase.mp hj).1 hm]
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),
      card_univ,Fintype.card_fin]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_assoc]

end Early.Ramsey
