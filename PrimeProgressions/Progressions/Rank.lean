import Progressions.Budget
open Finset Polynomial
noncomputable section
namespace Progressions.PET
open scoped Classical
variable {ι : Type} {n D : ℕ}

/-- The scalar projection suffices because the top monomials are
simultaneously nonzero in every coordinate. -/
theorem Invariant.common {d : ℕ} {q : Y d} (h : Invariant n q) (i j : Fin d) :
    (q i).natDegree = (q j).natDegree := by
  let e := univ.sup (fun a => (q a).natDegree)
  have he (a) : (q a).natDegree ≤ e := le_sup (f:=fun a => (q a).natDegree) (mem_univ a)
  have hh (a) : (q a).natDegree = e := by
    by_contra hn
    have hz : (q a).coeff e = 0 := coeff_eq_zero_of_natDegree_lt ((he a).lt_of_ne hn)
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero
      (show e ≠ 0 by have := he a;omega)
    have h1 (b : Fin d) : (q b).coeff e = 0 := by
      ext m
      by_contra hm
      exact (h e he b m (by simpa using hm)).2 a (by simp [hz])
    have h2 : e ≤ l := Finset.sup_le fun i _ => dropDegree (p:=q i) (k:=l)
      ((he i).trans_eq hl) (by have h' := h1 i; rw [hl] at h'; exact h')
    omega
  exact (hh i).trans (hh j).symm

def levels (s : Finset ι) (p : ι → Polynomial R) (j : ℕ) :=
  (s.filter fun a => (p a).natDegree = j).image (fun a => (p a).coeff j)

def rank (D : ℕ) (s : Finset ι) (p : ι → Polynomial R) (i : Fin D) :=
  (levels s p (D-i.val)).card

def live (s : Finset ι) (p : ι → Polynomial R) :=
  (s.filter fun a => 0 < (p a).natDegree) ×ˢ (univ : Finset Bool)

def copies (n : ℕ) (p : ι → Polynomial R) (a : ι × Bool) :=
  taylor (MvPolynomial.X (if a.2 then n+1 else n)) (p a.1)

@[simp] theorem copies_deg (p : ι → Polynomial R) (a : ι × Bool) :
    (copies n p a).natDegree = (p a.1).natDegree := natDegree_taylor _ _

theorem copy_levels (s : Finset ι) (p : ι → Polynomial R) (j : ℕ) (h : 0 < j) :
    levels (live s p) (copies n p) j = levels s p j := by
  ext z
  simp only [levels,mem_image,mem_filter,live,mem_product,mem_univ,and_true,copies_deg]
  constructor
  · rintro ⟨a,⟨⟨ha,_⟩,he⟩,rfl⟩
    exact ⟨a.1,⟨ha,he⟩,(top he.le _).symm⟩
  rintro ⟨a,⟨ha,he⟩,rfl⟩
  exact ⟨(a,false),⟨⟨ha,he.symm ▸ h⟩,he⟩,top he.le _⟩

theorem rank_le (D : ℕ) (s : Finset ι) (p : ι → Polynomial R) (i : Fin D) :
    rank D s p i ≤ s.card := card_image_le.trans (card_filter_le _ _)

end Progressions.PET
