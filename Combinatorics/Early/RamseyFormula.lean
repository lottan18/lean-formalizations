import Early.RamseyBranches

/-! Theorem 3.4. A terminal value m+2 is reached through an ordered pair
of distinct coordinates, with values 1 and m just before the last step.
For m = 1 the two orders account for the two children. -/

noncomputable section
open Finset
namespace Early.Ramsey
variable {r H : ℕ} {x : State r} {i j : Fin r} {m : ℕ}

def tip (i j : Fin r) (m : ℕ) : State r :=
  fun l => if l = i then 1 else if l = j then m else 0

def formula (x : State r) (H : ℕ) :=
  ∑ i, ∑ j ∈ univ.erase i, ∑ m ∈ Icc 1 H, ((m:ℝ)+2)*ways x (tip i j m)

def terminal (x : State r) (H : ℕ) (i : Fin r) : ℝ :=
  ∑ j ∈ univ.erase i, ∑ m ∈ Icc 1 H, if tip i j m = x then (m:ℝ)+2 else 0

lemma formula_step (H : ℕ) :
    Branches (fun x : State r => formula x H) (fun x => ∑ i, terminal x H i) :=
  Branches.sum _ (fun i _ => Branches.sum _ (fun j _ =>
    Branches.sum _ (fun m _ => Branches.point (tip i j m) ((m:ℝ)+2))))

lemma tip_active (hji : j ≠ i) (hm : 0 < m) : active (tip i j m) = {i,j} := by
  ext l
  by_cases hl : l = i
  · subst l; simp [tip]
  by_cases hl' : l = j <;> simp [tip,hl,hl',hji,hm]

lemma tip_down (hji : j ≠ i) (hm : 0 < m) : active (down (tip i j m) i) = {j} := by
  rw [active_erase (by simp [tip]),tip_active hji hm]
  simp [hji.symm]

lemma tip_of_single (ha : 2 ≤ (active x).card) (hd : active (down x i) = {j}) :
    j ≠ i ∧ tip i j (x j) = x := by
  have hi : x i = 1 := by
    by_cases h : 1 < x i
    · rw [active_down h] at hd
      rw [hd,card_singleton] at ha
      omega
    by_cases hu : x i = 0
    · have he : down x i = x := by
        funext l
        by_cases hl : l = i
        · subst l; simp [hu]
        simp [hl]
      rw [he] at hd
      rw [hd,card_singleton] at ha
      omega
    omega
  rw [active_erase hi] at hd
  have hji := (mem_erase.mp (show j ∈ (active x).erase i by simp [hd])).1
  refine ⟨hji,?_⟩
  funext l
  by_cases hli : l = i
  · subst l; simp [tip,hi]
  by_cases hlj : l = j
  · subst l; simp [tip,hji]
  have hn : l ∉ active x := fun hl =>
    hlj (mem_singleton.mp (hd ▸ (mem_erase.mpr ⟨hli,hl⟩) : l ∈ ({j} : Finset (Fin r))))
  simp [tip,hli,hlj,show x l = 0 by simpa using hn]

lemma terminal_other (hd : (active (down x i)).card ≠ 1) : terminal x H i = 0 := by
  apply sum_eq_zero
  intro j hj
  apply sum_eq_zero
  intro m hm
  refine if_neg ?_
  intro he
  rw [← he,tip_down (mem_erase.mp hj).1 (mem_Icc.mp hm).1,card_singleton] at hd
  exact hd rfl

lemma terminal_one (ha : 2 ≤ (active x).card) (hu : ∀ i, x i ≤ H)
    (hd : (active (down x i)).card = 1) : terminal x H i = mainTerm (down x i) := by
  obtain ⟨j,hj⟩ := card_eq_one.mp hd
  obtain ⟨hji,he⟩ := tip_of_single ha hj
  have hl : 0 < x j := by
    have h := mem_active.mp (show j ∈ active (down x i) by simp [hj])
    rwa [down_ne hji] at h
  rw [main_small hd.le,size_single hj,down_ne hji,terminal]
  rw [sum_eq_single_of_mem j (mem_erase.mpr ⟨hji,mem_univ _⟩)]
  · rw [sum_eq_single_of_mem (x j) (mem_Icc.mpr ⟨hl,hu _⟩),if_pos he]
    intro m _ hm
    exact if_neg fun he' => hm (by simpa [tip,hji] using congrFun he' j)
  intro l hli hlj
  apply sum_eq_zero
  intro m hm
  refine if_neg ?_
  intro he'
  have hd' := tip_down (mem_erase.mp hli).1 (mem_Icc.mp hm).1
  rw [he',hj] at hd'
  exact hlj (singleton_inj.mp hd').symm

lemma formula_small (ha : (active x).card ≤ 1) : formula x H = 0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j hj
  apply sum_eq_zero
  intro m hm
  have hi := (mem_erase.mp hj).1
  have hn : ¬ tip i j m ≤ x := by
    intro h
    have hu := card_le_card (active_mono h)
    rw [tip_active hi (mem_Icc.mp hm).1,card_pair hi.symm] at hu
    omega
  rw [ways,if_neg hn,mul_zero]

/-- Theorem 3.4. Use the same upper endpoint H for every j. All terms
with m > x j vanish since the branch is unreachable. -/
theorem theorem_3_4 (x : State r) (ha : 2 ≤ (active x).card) (hu : ∀ i, x i ≤ H) :
    mainTerm x = formula x H := by
  induction x using state_induction with
  | step x ih =>
    have ht : ∑ i, terminal x H i = ∑ i ∈ active x, terminal x H i := by
      apply Eq.symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      have he : down x i = x := by
        funext l
        by_cases hl : l = i
        · subst l; simp [show x i = 0 by simpa using hi]
        simp [hl]
      exact terminal_other (by rw [he]; omega)
    have he := formula_step (r:=r) H x
    dsimp only at he
    rw [main_step ha,he,ht,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases h : (active (down x i)).card = 1
    · rw [terminal_one ha hu h,formula_small h.le,zero_add]
    have hl := active_size_lower hi
    rw [terminal_other h,add_zero]
    exact ih i hi (by omega) (fun j => (down_le x i j).trans (hu j))

end Early.Ramsey
