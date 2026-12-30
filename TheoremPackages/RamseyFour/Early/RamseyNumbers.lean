import Early.RamseyStates

/-! Propositions 2.2 and 2.6. Keep all ambient colors, and use threshold
one when decreasing an inactive coordinate. Its pigeonhole contribution
is consequently zero. -/

noncomputable section
open Finset
namespace Early.Ramsey
variable {r s : ℕ} {x : State r} {y : State s}

def targets (x : State r) : Fin r → ℕ := fun i => x i + 2

open Classical in
def R (x : State r) : ℕ := Nat.find (exists_forcing (targets x) (by intro i; unfold targets; omega))

lemma R_spec (x : State r) : Forces (targets x) (R x) := by
  classical
  exact Nat.find_spec (exists_forcing (targets x) (by intro i; unfold targets; omega))

lemma R_le {n : ℕ} (h : Forces (targets x) n) : R x ≤ n := by
  classical
  exact Nat.find_min' (exists_forcing (targets x) (by intro i; unfold targets; omega)) h

lemma R_diag (r d : ℕ) : R (diag r d) = number r (d+2) (by omega) := rfl

lemma R_pos (i : Fin r) (x : State r) : 0 < R x := by
  by_contra! h
  obtain ⟨j,A,hA,hc,_⟩ := R_spec x ∅ (by simpa using h) (fun _ _ => i)
  have := card_le_card hA
  rw [hc,card_empty,targets] at this
  omega

lemma R_recur (x : State r) :
    (R x : ℝ) + (active x).card ≤ (∑ i ∈ active x, (R (down x i):ℝ)) + 2 := by
  let n (i : Fin r) := if 0 < x i then R (down x i) else 1
  have h (i : Fin r) : Forces (lower (targets x) i) (n i) := by
    by_cases hi : 0 < x i
    · have he : lower (targets x) i = targets (down x i) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp only [lower,targets,down_self,if_true]
          omega
        simp [lower,targets,hj]
      rw [he,show n i = R (down x i) by simp [n,hi]]
      exact R_spec _
    have he : n i = 1 := if_neg hi
    intro S hS c
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨i,{z},singleton_subset_iff.mpr hz,by simp [lower,targets,Nat.eq_zero_of_not_pos hi],
      by simp⟩
  have hu := R_le (recursion (t:=targets x) (fun i => Nat.succ_pos _) h)
  have he : ∑ i, (n i - 1) = ∑ i ∈ active x, (R (down x i)-1) := by
    rw [active,sum_filter]
    refine sum_congr rfl ?_
    intro i _
    by_cases hi : 0 < x i <;> simp [n,hi]
  have hv : ∑ i ∈ active x, R (down x i) =
      (∑ i ∈ active x, (R (down x i)-1)) + (active x).card := by
    have hf : ∀ i, R (down x i) = R (down x i)-1+1 :=
      fun i => (Nat.sub_add_cancel (R_pos i _)).symm
    exact (sum_congr rfl fun i _ => hf i).trans (by simp only [sum_add_distrib,sum_const,
      smul_eq_mul,mul_one])
  rw [he] at hu
  have hl : R x + (active x).card ≤ (∑ i ∈ active x, R (down x i)) + 2 := by omega
  exact_mod_cast hl

/-- Removing all inactive colors and relabelling the remaining ones. -/
lemma R_embedding (hs : 0 < s) (f : Fin s ↪ Fin r) (h : ∀ i, x (f i) = y i)
    (hr : ∀ i ∉ Set.range f, x i = 0) : R x = R y := by
  classical
  have : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  apply le_antisymm
  · apply R_le
    intro S hS c
    by_cases he : ∃ a ∈ S, ∃ b ∈ S, a < b ∧ c a b ∉ Set.range f
    · obtain ⟨a,ha,b,hb,hab,hc⟩ := he
      refine ⟨c a b,{a,b},insert_subset ha (singleton_subset_iff.mpr hb),
        by simp [targets,hr _ hc,hab.ne],?_⟩
      intro j hj l hl hjl
      simp only [mem_insert,mem_singleton] at hj hl
      rcases hj with rfl|rfl <;> rcases hl with rfl|rfl <;> first | rfl | omega
    obtain ⟨i,A,hA,hc,hm⟩ := R_spec y S hS (fun a b => Function.invFun f (c a b))
    refine ⟨f i,A,hA,by simpa [targets,h] using hc,?_⟩
    intro a ha b hb hab
    have hi := hm a ha b hb hab
    change Function.invFun f (c a b) = i at hi
    have hr' : c a b ∈ Set.range f := by
      by_contra hn
      exact he ⟨a,hA ha,b,hA hb,hab,hn⟩
    rw [← hi]
    exact (Function.invFun_eq hr').symm
  apply R_le
  intro S hS c
  obtain ⟨i,A,hA,hc,hm⟩ := R_spec x S hS (fun a b => f (c a b))
  have he : 1 < A.card := by rw [hc,targets]; omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp he
  have hi : i ∈ Set.range f := by
    rcases lt_or_gt_of_ne hab with hl|hl
    · exact ⟨_,hm a ha b hb hl⟩
    exact ⟨_,hm b hb a ha hl⟩
  obtain ⟨j,rfl⟩ := hi
  exact ⟨j,A,hA,by simpa [targets,h] using hc,
    fun a ha b hb hab => f.injective (hm a ha b hb hab)⟩

lemma R_mark (S : Finset (Fin r)) (hs : 0 < S.card) :
    R (mark S) = number S.card 3 (by decide) := by
  let e := (equivFinOfCardEq (s:=S) rfl).symm
  let f : Fin S.card ↪ Fin r := ⟨fun i => (e i).val,
    fun i j h => e.injective (Subtype.ext h)⟩
  rw [← show R (diag S.card 1) = number S.card 3 (by decide) from R_diag _ _]
  refine R_embedding hs f (fun i => mark_in (e i).property) ?_
  intro i hi
  apply mark_out
  intro h
  obtain ⟨a,ha⟩ := e.surjective ⟨i,h⟩
  exact hi ⟨a,congrArg Subtype.val ha⟩

end Early.Ramsey
