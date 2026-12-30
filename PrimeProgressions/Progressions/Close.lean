import Progressions.Schedule
open Polynomial Finset
noncomputable section
namespace Progressions.PET
variable {d n k : ℕ} {p q : Y d}

theorem descend_close (h : Invariant n (p-q)) (hc : Invariant n p)
    (l : ℕ) (hp : ∀ i, (p i).natDegree ≤ l) (hq : ∀ i, (q i).natDegree ≤ l)
    (hk : ∀ i, ((shift n p - shift (n+1) q) i).natDegree ≤ k) :
    (∀ i, ((p-q) i).natDegree ≤ k) ∧ (∀ i, (p i).natDegree ≤ k+1) := by
  induction l with
  | zero =>
    exact ⟨fun i => (natDegree_sub_le _ _).trans (max_le ((hp i).trans (Nat.zero_le _))
      ((hq i).trans (Nat.zero_le _))),fun i => (hp i).trans (Nat.zero_le _)⟩
  | succ l ih =>
    by_cases hl : l < k
    · exact ⟨fun i => (natDegree_sub_le _ _).trans (max_le ((hp i).trans hl)
        ((hq i).trans hl)),fun i => (hp i).trans (by omega)⟩
    have he (i) : (p i).coeff (l+1) = (q i).coeff (l+1) := by
      apply sub_eq_zero.mp
      rw [← coeff_sub]
      change ((p-q) i).coeff _ = 0
      rw [← shift_top hp hq n (n+1)]
      exact coeff_eq_zero_of_natDegree_lt ((hk i).trans_lt (by omega))
    have hd (i) : ((p-q) i).natDegree ≤ l := by
      apply dropDegree ((natDegree_sub_le _ _).trans (max_le (hp i) (hq i)))
      simp [he i]
    have hu := hc (l+1) hp
    have hv := h l hd
    by_cases heq : l = k
    · subst k
      exact ⟨hd,hp⟩
    have hzero (i) : (p i).coeff (l+1) = 0 := by
      by_contra hi
      have hn := newLead_ne (z:=↑(l+1:ℕ)) (by positivity) hu hv hi
      rw [← next_shift hp hq he] at hn
      exact hn (coeff_eq_zero_of_natDegree_lt ((hk i).trans_lt (by omega)))
    exact ih (fun i => dropDegree (hp i) (hzero i))
      (fun i => dropDegree (hq i) ((he i).symm.trans (hzero i)))


theorem cross_close (h : Invariant n (p-q)) (hc : Invariant n p) (i : Fin d)
    (hk : ((shift n p - shift (n+1) q) i).natDegree ≤ k) :
    ((p-q) i).natDegree ≤ k ∧ (p i).natDegree ≤ k+1 := by
  let m := fun i => max (p i).natDegree (q i).natDegree
  have hh := descend_close h hc (univ.sup m)
    (fun j => (le_max_left _ _).trans (le_sup (f:=m) (mem_univ j)))
    (fun j => (le_max_right _ _).trans (le_sup (f:=m) (mem_univ j)))
    (fun j => ((cross h hc).common j i).le.trans hk)
  exact ⟨hh.1 i,hh.2 i⟩

theorem same_deg (p q : Y d) (a : ℕ) (i : Fin d) :
    ((shift a p - shift a q) i).natDegree = ((p-q) i).natDegree := by
  simp only [Pi.sub_apply,shift,← map_sub,natDegree_taylor]

theorem reverse_deg (p q : Y d) (i : Fin d) :
    ((p-q) i).natDegree = ((q-p) i).natDegree := by
  rw [← neg_sub,Pi.neg_apply,natDegree_neg]

end Progressions.PET
