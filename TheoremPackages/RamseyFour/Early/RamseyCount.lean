import Early.RamseyRewards

/-! Equation (6). We index by n = r−j, the number of colors retained.
The multinomial has n−1 entries d−1, one entry d−2, and r−n entries d,
where d = k−2. -/

noncomputable section
open Finset
namespace Early.Ramsey
variable {r n d : ℕ} {S : Finset (Fin r)} {i : Fin r}

def branchPaths (r d n : ℕ) :=
  fact (r*d-n-1) / ((fact d)^(r-n)*(fact (d-2)*(fact (d-1))^(n-1)))

def multiplicity (r d n : ℕ) := (r.choose n:ℝ)*n*branchPaths r d n

lemma multiplicity_nonneg (r d n : ℕ) : 0 ≤ multiplicity r d n := by
  have := fact_pos (r*d-n-1)
  have h₁ := fact_pos d
  have h₂ := fact_pos (d-2)
  have h₃ := fact_pos (d-1)
  unfold multiplicity branchPaths
  positivity

lemma branch_le (hd : 2 ≤ d) (S : Finset (Fin r)) (i) :
    branch S i ≤ diag r d := by
  intro j
  rw [diag_apply]
  unfold branch
  split
  · exact hd
  exact (mark_le_one S j).trans (by omega)

lemma size_branch (hi : i ∈ S) : size (branch S i) = S.card+1 := by
  have he := size_down (x:=branch S i) (i:=i) (by rwa [branch_active hi])
  rw [down_branch hi,size_mark] at he
  exact he.symm

lemma size_diff {x y : State r} (h : y ≤ x) : size (x-y) = size x - size y := by
  simp only [size,Pi.sub_apply]
  exact sum_tsub_distrib _ fun i _ => h i

lemma ways_branch (hd : 2 ≤ d) (hi : i ∈ S) :
    ways (diag r d) (branch S i) = branchPaths r d S.card := by
  have h := branch_le hd S i
  let f (l : Fin r) := fact ((diag r d - branch S i) l)
  have h₁ (l) (hl : l ∈ univ \ S) : f l = fact d := by
    have hn := (mem_sdiff.mp hl).2
    have hne : l ≠ i := fun h' => hn (h' ▸ hi)
    simp [f,branch,hne,hn]
  have h₂ (l) (hl : l ∈ S.erase i) : f l = fact (d-1) := by
    obtain ⟨hne,hl⟩ := mem_erase.mp hl
    simp [f,branch,hne,hl]
  have he : denom (diag r d - branch S i) =
      fact d^(r-S.card)*(fact (d-2)*fact (d-1)^(S.card-1)) := by
    change (∏ i, f i) = _
    rw [← prod_sdiff (subset_univ S),← mul_prod_erase _ f hi,
      prod_congr rfl h₁,prod_congr rfl h₂,prod_const,prod_const,card_sdiff_of_subset
      (subset_univ S),card_univ,Fintype.card_fin,card_erase_of_mem hi]
    simp [f]
  rw [ways,if_pos h,C,size_diff h,size_diag,size_branch hi,Nat.sub_add_eq,he]
  rfl

lemma totalReward_diag (hd : 2 ≤ d) (r : ℕ) (g : ℕ → ℝ) :
    totalReward g (diag r d) = ∑ n ∈ Icc 3 r, multiplicity r d n * prize g n := by
  let f (n : ℕ) := (n:ℝ)*branchPaths r d n*prize g n
  have he (S : Finset (Fin r)) (_ : S ∈ eligible r) :
      ∑ i ∈ S, prize g S.card * ways (diag r d) (branch S i) = f S.card := by
    rw [sum_congr rfl (fun i hi => congrArg (prize g S.card * ·) (ways_branch hd hi)),
      sum_const,nsmul_eq_mul]
    unfold f
    ring
  have he' : (univ : Finset (Finset (Fin r))) = (univ : Finset (Fin r)).powerset := by
    ext i
    simp
  have hr : Icc 3 r = (range (r+1)).filter (fun n => 3 ≤ n) := by
    ext i
    simp only [mem_Icc,mem_filter,mem_range]
    omega
  rw [totalReward,sum_congr rfl he,eligible,sum_filter,he',
    sum_powerset_apply_card (fun n => if 3 ≤ n then f n else 0),card_univ,Fintype.card_fin,
    hr,sum_filter]
  apply sum_congr rfl
  intro n _
  split
  · rw [nsmul_eq_mul]
    unfold multiplicity f
    ring
  simp

end Early.Ramsey
