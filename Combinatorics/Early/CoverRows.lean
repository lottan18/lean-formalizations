import Early.CoverPrune

/-! Forgetting labels in the partition by powers of two. -/
namespace Early.Cover

def rows (w : ℕ) (f : ℕ → ℕ) := ((List.range w).map f).filter (fun t => decide (0 < t))

def charge (f : ℕ → ℕ) (i v : ℕ) (j : ℕ) := if j = i then f j - v else f j

variable {w i v : ℕ} {f : ℕ → ℕ} {A : Rows}

theorem rows_split (w : ℕ) (f : ℕ → ℕ) :
    rows (w+w) (fun i => f (i%w)) = rows w f ++ rows w f := by
  have he : (List.range w).map (fun i => f (i%w)) = (List.range w).map f :=
    List.map_congr_left fun i hi => by rw [Nat.mod_eq_of_lt (List.mem_range.mp hi)]
  have he' : (List.range w).map ((fun i => f (i%w)) ∘ (fun i => w+i)) = (List.range w).map f :=
    List.map_congr_left fun i hi => by
      simp [Nat.add_mod_left,Nat.mod_eq_of_lt (List.mem_range.mp hi)]
  rw [rows,List.range_add,List.map_append,List.map_map,he,he',List.filter_append]
  rfl

theorem rows_done (h : ∀ x, f (x%w) ≤ 0) : rows w f = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro t ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  have he := h i
  rw [Nat.mod_eq_of_lt (List.mem_range.mp hi)] at he
  simp [Nat.eq_zero_of_le_zero he]

theorem rows_debit (hA : A.Perm (rows w f)) (hi : i < w) (ht : 0 < f i) (v : ℕ) :
    f i ∈ A ∧ (debit A (f i) v).Perm (rows w (charge f i v)) := by
  let R := (List.range w).erase i
  let Z := (R.map f).filter (fun t => decide (0 < t))
  have hu (g : ℕ → ℕ) : (rows w g).Perm
      ((g i :: R.map g).filter (fun t => decide (0 < t))) :=
    ((List.perm_cons_erase (List.mem_range.mpr hi)).map g).filter _
  have he : A.Perm (f i :: Z) := by
    have hz := hu f
    rw [List.filter_cons_of_pos (by simp [ht])] at hz
    exact hA.trans hz
  obtain ⟨hm,hr⟩ := List.cons_perm_iff_perm_erase.mp he.symm
  refine ⟨hm, List.Perm.trans ?_ (hu (charge f i v)).symm⟩
  have eq : R.map (charge f i v) = R.map f := by
    refine List.map_congr_left fun j hj => ?_
    have h : j ≠ i := by rintro rfl; exact List.nodup_range.not_mem_erase hj
    simp [charge,h]
  rw [eq,debit]
  by_cases h : v < f i
  · rw [if_pos h,List.filter_cons_of_pos (by simp [charge,h])]
    rw [show charge f i v i = f i - v by simp [charge]]
    exact List.Perm.cons _ hr.symm
  · rw [if_neg h,List.filter_cons_of_neg (by simp [charge,h])]
    exact hr.symm

end Early.Cover
