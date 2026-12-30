import Progressions.Close
open Polynomial Finset
noncomputable section
namespace Progressions.PET
variable {d n k : ℕ} {ι : Type} {p : ι → Y d} {r a : ι} {i : Fin d}

/-- The root and all its linear neighbors have pairwise distinct slopes.
The root itself has slope zero. -/
def Separated (p : ι → Y d) (i : Fin d) (r : ι) :=
  ∀ x y, (projected p i x r).natDegree ≤ 1 → (projected p i y r).natDegree ≤ 1 →
    (projected p i y x).natDegree = 0 → x = y

theorem near (hp : System n p) (hn : 1 < (projected p i a r).natDegree)
    (x : ι × Bool) (hx : (projected (double n p a id) i x (r,false)).natDegree ≤ 1) :
    (projected p i x.1 r).natDegree ≤ 1 ∧ 1 < (projected p i a x.1).natDegree := by
  have hh : (projected p i x.1 r).natDegree ≤ 1 := by
    have he : (p r - p a) - (p x.1 - p a) = p r - p x.1 := sub_sub_sub_cancel_right _ _ _
    simp only [projected,double,id_eq,Bool.false_eq_true,if_false] at hx
    split at hx
    · have hdiff : Invariant n ((p r - p a) - (p x.1 - p a)) := he.symm ▸ hp r x.1
      have ht := (cross_close hdiff (hp r a) i hx).1
      rwa [he] at ht
    rw [same_deg,he] at hx
    exact hx
  refine ⟨hh,?_⟩
  by_contra! hc
  apply hn.not_ge
  have he : p r - p a = p r - p x.1 + (p x.1 - p a) := by abel
  rw [projected,he,Pi.add_apply]
  exact (natDegree_add_le _ _).trans (max_le hh hc)

theorem different (hp : System n p) (x y : ι)
    (hx : 1 < (projected p i a x).natDegree)
    (hz : (projected (double n p a id) i (y,true) (x,false)).natDegree = 0) : False := by
  have hdiff : Invariant n ((p x - p a) - (p y - p a)) := by
    rw [sub_sub_sub_cancel_right]
    exact hp _ _
  exact hx.not_ge (cross_close hdiff (hp x a) i hz.le).2

/-- Lemma 3.2 for a genuine nonlinear pivot, including the inactive nodes. -/
theorem Separated.step (h : Separated p i r) (hp : System n p)
    (hn : 1 < (projected p i a r).natDegree) :
    Separated (double n p a id) i (r,false) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ hx hy hz
  have ⟨hx',hx''⟩ := near hp hn _ hx
  have ⟨hy',hy''⟩ := near hp hn _ hy
  cases u <;> cases v
  · have he : x = y := h x y hx' hy' (by
      simpa only [projected,double,id_eq,Bool.false_eq_true,if_false,
        same_deg,sub_sub_sub_cancel_right] using hz)
    rw [he]
  · exact (different hp x y hx'' hz).elim
  · unfold projected at hz
    rw [reverse_deg] at hz
    exact (different hp y x hy'' hz).elim
  · have he : x = y := h x y hx' hy' (by
      simpa only [projected,double,id_eq,if_true,same_deg,sub_sub_sub_cancel_right] using hz)
    rw [he]

end Progressions.PET
