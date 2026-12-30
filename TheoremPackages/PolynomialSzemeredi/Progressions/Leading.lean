import Progressions.Support
open Finset
noncomputable section
namespace Progressions.PET
variable {d n : ℕ}
open Polynomial

/-- If the y-degree is at most k then the coefficient at k is a
multilinear vector whose monomials have nonzero entries in every
coordinate. This also handles the zero vector. -/
def Invariant (n : ℕ) (p : Y d) := ∀ k : ℕ, (∀ i, (p i).natDegree ≤ k) →
  Good n (fun i => (p i).coeff k)

def shift (a : ℕ) (p : Y d) : Y d := fun i => taylor (MvPolynomial.X a) (p i)

theorem top {p : Polynomial R} {k : ℕ} (h : p.natDegree ≤ k) (a : R) :
    (taylor a p).coeff k = p.coeff k := by
  rcases h.eq_or_lt with he | hl
  · rw [← he,coeff_taylor_natDegree];rfl
  rw [coeff_eq_zero_of_natDegree_lt (show (taylor a p).natDegree < k by
    rwa [natDegree_taylor]),coeff_eq_zero_of_natDegree_lt hl]

theorem nextCoeff {p : Polynomial R} {k : ℕ} (h : p.natDegree ≤ k+1) (a : R) :
    (taylor a p).coeff k = p.coeff k + (↑(k+1:ℕ):R)*p.coeff (k+1)*a := by
  rw [taylor_coeff,eval_eq_sum_range' (show (hasseDeriv k p).natDegree < 2 from
    lt_of_le_of_lt (natDegree_hasseDeriv_le p k) (by omega)),sum_range_succ,sum_range_one]
  simp only [hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,
    pow_one,add_comm 1 k,Nat.choose_succ_self_right]

variable {p q : Y d} {k : ℕ}

theorem shift_top (hp : ∀ i, (p i).natDegree ≤ k) (hq : ∀ i, (q i).natDegree ≤ k)
    (a b : ℕ) (i : Fin d) :
    ((shift a p - shift b q) i).coeff k = ((p-q) i).coeff k := by
  simp only [Pi.sub_apply,coeff_sub,shift,top (hp i),top (hq i)]

theorem next_shift (hp : ∀ i, (p i).natDegree ≤ k+1) (hq : ∀ i, (q i).natDegree ≤ k+1)
    (he : ∀ i, (p i).coeff (k+1) = (q i).coeff (k+1)) (i : Fin d) :
    ((shift n p - shift (n+1) q) i).coeff k =
      newLead n (↑(k+1:ℕ)) (fun j => (p j).coeff (k+1)) (fun j => ((p-q) j).coeff k) i := by
  simp only [Pi.sub_apply,coeff_sub,shift,nextCoeff (hp i),nextCoeff (hq i),← he i,
    newLead,map_neg,map_natCast]
  ring

theorem dropDegree {p : Polynomial R} (h : p.natDegree ≤ k+1)
    (hz : p.coeff (k+1) = 0) : p.natDegree ≤ k := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro l hl
  rcases eq_or_lt_of_le (show k+1 ≤ l by omega) with he|ht
  · rwa [← he]
  exact coeff_eq_zero_of_natDegree_lt (h.trans_lt ht)

theorem shift_le (h : Invariant n (p-q)) (a b : ℕ)
    (hp : ∀ i, (p i).natDegree ≤ k) (hq : ∀ i, (q i).natDegree ≤ k) :
    Good (n+2) (fun i => ((shift a p - shift b q) i).coeff k) := by
  simp_rw [shift_top hp hq]
  exact (h k (fun i => (natDegree_sub_le _ _).trans (max_le (hp i) (hq i)))).weaken

theorem shift_same (h : Invariant n (p-q)) (a : ℕ) :
    Invariant (n+2) (shift a p - shift a q) := by
  intro k hk
  have he (i : Fin d) : (shift a p - shift a q) i = taylor (MvPolynomial.X a) ((p-q) i) := by
    simp [shift]
  simp_rw [he,natDegree_taylor] at hk
  simp_rw [he,top (hk _)]
  exact (h k hk).weaken

theorem shift_cross (h : Invariant n (p-q)) (hc : Invariant n p)
    (l : ℕ) (hp : ∀ i, (p i).natDegree ≤ l) (hq : ∀ i, (q i).natDegree ≤ l)
    (hk : ∀ i, ((shift n p - shift (n+1) q) i).natDegree ≤ k) :
    Good (n+2) (fun i => ((shift n p - shift (n+1) q) i).coeff k) := by
  induction l with
  | zero =>
    exact shift_le h _ _ (fun i => (hp i).trans (Nat.zero_le k))
      (fun i => (hq i).trans (Nat.zero_le k))
  | succ l ih =>
    by_cases hl : l < k
    · exact shift_le h _ _ (fun i => (hp i).trans hl) (fun i => (hq i).trans hl)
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
      simp_rw [next_shift hp hq he]
      exact hu.step hv _
    have hzero (i) : (p i).coeff (l+1) = 0 := by
      by_contra hi
      have hn := newLead_ne (z:=↑(l+1:ℕ)) (by positivity) hu hv hi
      rw [← next_shift hp hq he] at hn
      exact hn (coeff_eq_zero_of_natDegree_lt ((hk i).trans_lt (by omega)))
    exact ih (fun i => dropDegree (hp i) (hzero i))
      (fun i => dropDegree (hq i) ((he i).symm.trans (hzero i)))

theorem cross (h : Invariant n (p-q)) (hc : Invariant n p) :
    Invariant (n+2) (shift n p - shift (n+1) q) := by
  let m := fun i => max (p i).natDegree (q i).natDegree
  intro k hk
  exact shift_cross h hc (univ.sup m)
    (fun i => (le_max_left _ _).trans (le_sup (f:=m) (mem_univ i)))
    (fun i => (le_max_right _ _).trans (le_sup (f:=m) (mem_univ i))) hk

end Progressions.PET
