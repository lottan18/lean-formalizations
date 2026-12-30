import Progressions.Checked
open Polynomial Finset
noncomputable section
namespace Progressions.PET
open scoped Classical
variable {ι : Type} {d n k W : ℕ} {i : Fin d} {s t : Finset ι}

/-- Keep each stationary weight once, and both copies of each moving
weight, including those that are no longer active. -/
def keep (t : Finset ι) (q : ι → Polynomial R) :=
  (t ×ˢ (univ : Finset Bool)).filter fun x => x.2 = false ∨ 0 < (q x.1).natDegree

@[simp] theorem mem_keep (q : ι → Polynomial R) (x : ι × Bool) :
    x ∈ keep t q ↔ x.1 ∈ t ∧ (x.2 = false ∨ 0 < (q x.1).natDegree) := by
  simp [keep]

theorem live_subset (q : ι → Polynomial R) (h : s ⊆ t) : live s q ⊆ keep t q := by
  intro x hx
  have ⟨ha,hb⟩ := mem_filter.mp (mem_product.mp hx).1
  exact (mem_keep q x).mpr ⟨h ha,.inr hb⟩

theorem opposite {p q : Y d} (hp : Invariant n p)
    (hd : Invariant n (p-q)) (hj : Fin d) (hmove : 0 < (q hj).natDegree) :
    shift n p hj ≠ shift (n+1) q hj := by
  intro he
  have hz : (shift n p - shift (n+1) q) hj = 0 := sub_eq_zero.mpr he
  have ⟨ht,hu⟩ := cross_close hd hp hj (show
      ((shift n p - shift (n+1) q) hj).natDegree ≤ 0 by rw [hz,natDegree_zero])
  have h0 (j) : ((p-q) j).natDegree ≤ 0 := ((hd.common j hj).le.trans ht)
  have h1 (j) : (p j).natDegree ≤ 0+1 := (hp.common j hj).le.trans hu
  have h2 (j) : (q j).natDegree ≤ 0+1 := by
    have e : q j = p j - (p-q) j := by simp
    rw [e]
    exact (natDegree_sub_le _ _).trans (max_le (h1 j) ((h0 j).trans (Nat.zero_le _)))
  have hc (j) : (p j).coeff (0+1) = (q j).coeff (0+1) := by
    apply sub_eq_zero.mp
    rw [← coeff_sub]
    exact coeff_eq_zero_of_natDegree_lt ((h0 j).trans_lt (by decide))
  have hn : (p hj).coeff (0+1) ≠ 0 :=
    fun hg => hmove.not_ge (dropDegree (h2 hj) ((hc hj).symm.trans hg))
  have hh := newLead_ne (z:=↑(0+1:ℕ)) (by decide) (hp 1 h1) (hd 0 h0) hn
  rw [← next_shift h1 h2 hc,hz,coeff_zero] at hh
  exact hh rfl

def UniqueAt (t : Finset ι) (p : ι → Y d) :=
  ∀ j : Fin d, Set.InjOn (fun x => p x j) t

theorem UniqueAt.step {p : ι → Y d} (h : UniqueAt t p) (hp : System n p)
    (a : ι) (i : Fin d) : UniqueAt (keep t (projected p i a)) (double n p a id) := by
  rintro j ⟨x,u⟩ hx ⟨y,v⟩ hy he
  simp only [SetLike.mem_coe,mem_keep] at hx hy
  have hs (x y : ι) : Invariant n ((p x - p a) - (p y - p a)) := by
    rw [sub_sub_sub_cancel_right]
    exact hp _ _
  have ht (x : ι) (h' : (x,true) ∈ keep t (projected p i a)) :
      0 < ((p x - p a) j).natDegree := by
    rw [(hp x a).common j i]
    simpa [mem_keep,projected] using ((mem_keep _ _).mp h').2
  cases u <;> cases v
  · have e := (taylor_injective (MvPolynomial.X n)) (show taylor _ ((p x - p a) j) = taylor _ ((p y - p a) j) from he)
    simp only [Pi.sub_apply,sub_left_inj] at e
    exact Prod.ext (h j hx.1 hy.1 e) rfl
  · exact (opposite (hp x a) (hs x y) j (ht y ((mem_keep _ _).mpr hy)) he).elim
  · exact (opposite (hp y a) (hs y x) j (ht x ((mem_keep _ _).mpr hx)) he.symm).elim
  · have e := (taylor_injective (MvPolynomial.X (n+1))) (show taylor _ ((p x - p a) j) = taylor _ ((p y - p a) j) from he)
    simp only [Pi.sub_apply,sub_left_inj] at e
    exact Prod.ext (h j hx.1 hy.1 e) rfl

end Progressions.PET
