import Early.Differences
open Finset
namespace Early.Differences
variable {A : Finset ℕ} {X : ℕ → Prop} {k : ℕ}

def prune (p : ℕ → Bool) (B : ℕ → ℕ) (N : ℕ) : ℕ → List ℕ → ℕ → Bool
  | _, [], _ => true
  | 0, _::_, _ => false
  | _+1, _::_, 0 => false
  | n+1, x::xs, k+1 =>
      if x+1 < N ∧ B (x+1) ≤ k+1 ∧ xs.all (· ≤ x) then true else
      prune p B N n (xs.filter fun y => !p (y-x) && !p (x-y)) k &&
      prune p B N n xs (k+1)


theorem cached (B : ℕ → ℕ) (N : ℕ) (hb : ∀ i < N, Bound X i (B i)) (p : ℕ → Bool) (hp : ∀ n, p n = true → 0 < n ∧ X n)
    (fuel : ℕ) (xs : List ℕ) (h : prune p B N fuel xs k = true)
    (ha : ∀ x ∈ A, x ∈ xs) (hf : Free X A) : A.card ≤ k := by
  induction fuel generalizing xs A k with
  | zero =>
    cases xs with
    | nil => simp [show A = ∅ from eq_empty_iff_forall_notMem.mpr
        (fun x hx => by simpa using ha x hx)]
    | cons => simp [prune] at h
  | succ n ih =>
    cases xs with
    | nil => simp [show A = ∅ from eq_empty_iff_forall_notMem.mpr
        (fun x hx => by simpa using ha x hx)]
    | cons x xs =>
      cases k with
      | zero => simp [prune] at h
      | succ k =>
        rw [prune] at h
        split at h
        · rename_i hc
          refine (hb _ hc.1 A ?_ hf).trans hc.2.1
          intro a haa
          apply mem_range.mpr
          rcases List.mem_cons.mp (ha a haa) with rfl|hh
          · omega
          · exact Nat.lt_succ_of_le (of_decide_eq_true (List.all_eq_true.mp hc.2.2 _ hh))
        rw [Bool.and_eq_true] at h
        by_cases hx : x ∈ A
        · have hh : (A.erase x).card ≤ k := by
            apply ih _ h.1
            · intro y hy
              obtain ⟨hne,hy'⟩ := mem_erase.mp hy
              have h₁ : p (y-x) = false := by
                by_contra! e
                obtain ⟨h₁,h₂⟩ := hp _ (by simpa using e)
                exact hf y hy' x hx (by omega) h₂
              have h₂ : p (x-y) = false := by
                by_contra! e
                obtain ⟨h₁,h₂⟩ := hp _ (by simpa using e)
                exact hf x hx y hy' (by omega) h₂
              simp [h₁,h₂,(List.mem_cons.mp (ha y hy')).resolve_left hne]
            exact fun a ha b hb => hf a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
          rw [card_erase_of_mem hx] at hh
          omega
        · exact ih xs h.2 (fun y hy => (List.mem_cons.mp (ha y hy)).resolve_left
            (fun he => hx (he ▸ hy))) hf


end Early.Differences
