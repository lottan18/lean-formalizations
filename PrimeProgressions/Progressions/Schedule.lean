import Progressions.Descent
open Polynomial Finset
noncomputable section
namespace Progressions.PET
open scoped Classical
variable {ι : Type} {n D d k W : ℕ}

def projected (p : ι → Y d) (i : Fin d) (a b : ι) := (p b - p a) i

/-- A complete schedule on the active nodes. The next step selects
one pivot with degree at least two relative to the distinguished node.
Each nonstationary node is duplicated and both copies stay active. -/
inductive Schedule (i : Fin d) : ℕ → {ι : Type} → Finset ι → (ι → Y d) → ι → ℕ → Prop
  | finish {n : ℕ} {ι : Type} {s : Finset ι} {p : ι → Y d} {r : ι} :
    r ∈ s → System n p →
    (∀ x ∈ s, ∀ j, (projected p j r x).natDegree ≤ 1) →
    Schedule i n s p r 0
  | step {n l : ℕ} {ι : Type} {s : Finset ι} {p : ι → Y d} {r : ι} (a : ι) :
    r ∈ s → a ∈ s → 1 < (projected p i a r).natDegree →
    System n p →
    Schedule i (n+2) (live s (projected p i a)) (double n p a id) (r,false) l →
    Schedule i n s p r (l+1)

theorem schedule_aux (i : Fin d) (m : ℕ) {n : ℕ}
    {ι : Type} (s : Finset ι) (p : ι → Y d) (r a : ι)
    (hp : System n p) (ha : a ∈ s) (hm : Maximal s (projected p i a) r D)
    (hf : fuel D s (projected p i a) ≤ m) :
    ∃ l ≤ m, Schedule i n s p r l := by
  by_cases ht : 1 < (projected p i a r).natDegree
  · obtain ⟨b,hb,hb',hd⟩ := descent n s (projected p i a) r hm ht
    have hm' : Maximal (live s (projected p i a))
        (projected (double n p a id) i b) (r,false) D := hb'
    obtain ⟨l,hl,hh⟩ := schedule_aux i (m-1) _ _ _ _
      (hp.double_step a id) hb hm' (Nat.le_sub_one_of_lt (hd.trans_le hf))
    exact ⟨l+1,by omega,.step a hm.1 ha ht hp hh⟩
  refine ⟨0,Nat.zero_le _,.finish hm.1 hp ?_⟩
  intro x hx j
  unfold projected
  rw [(hp x r).common j i,← sub_sub_sub_cancel_right (p x) (p r) (p a),Pi.sub_apply]
  apply (natDegree_sub_le _ _).trans
  exact max_le ((hm.2.2 x hx).trans (not_lt.mp ht)) (not_lt.mp ht)
termination_by m
decreasing_by omega

theorem schedule (i : Fin d) (s : Finset ι) (p : ι → Y d) (r : ι)
    (hp : System n p) (hr : r ∈ s)
    (hD : ∀ b ∈ s, ((p r - p b) i).natDegree ≤ D) :
    ∃ l ≤ uniformBound D s.card (fun x => 2*x), Schedule i n s p r l := by
  obtain ⟨a,ha,he⟩ := exists_max_image s (fun b => ((p r - p b) i).natDegree) ⟨r,hr⟩
  have hh : Extreme s (fun b => p b i) r a := ⟨ha,he⟩
  exact schedule_aux i _ s p r a hp ha ⟨hr,hD a ha,normalize _ _ _ _ hh⟩
    (potential_le_uniformBound _ _ le_rfl (rank_le _ _ _))

theorem schedule_of_family (i : Fin d) (P : Family d k) (hP : generalPosition P)
    (r : Fin k) (hw : 0 < W) (hp : ∀ b, (P r i - P b i).natDegree ≤ D) :
    ∃ l ≤ uniformBound D k (fun x => 2*x), Schedule i 0 univ (initial P W) r l := by
  have ht (b : Fin k) (_ : b ∈ (univ : Finset (Fin k))) :
      ((initial P W r - initial P W b) i).natDegree ≤ D := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    cases j with
    | zero => omega
    | succ j =>
      rw [initial_coeff,coeff_eq_zero_of_natDegree_lt ((hp b).trans_lt hj),zero_mul,map_zero]
  simpa only [card_univ,Fintype.card_fin] using
    schedule i univ _ r (start P hP hw) (mem_univ _) ht

end Progressions.PET
