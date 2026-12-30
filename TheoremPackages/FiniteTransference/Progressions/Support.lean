import Progressions.Statements
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.MvPolynomial.CommRing
open Finset
noncomputable section
namespace Progressions.PET
variable {d n : ℕ}

/-- Parameter variables live in ℕ. At stage n only variables below n
occur in the leading coefficients. The main variable y is separate. -/
abbrev R := MvPolynomial ℕ ℤ
abbrev Mon := ℕ →₀ ℕ
abbrev Y (d : ℕ) := Fin d → Polynomial R
open MvPolynomial

def SquarefreeBelow (n : ℕ) (m : Mon) :=
  ∀ j, m j ≠ 0 → j < n ∧ m j = 1

def Good (n : ℕ) (c : Fin d → R) :=
  ∀ (i : Fin d) (m : Mon), coeff m (c i) ≠ 0 →
    SquarefreeBelow n m ∧ ∀ j, coeff m (c j) ≠ 0

variable {c e : Fin d → R}

theorem Good.weaken (h : Good n c) : Good (n+2) c := by
  intro i m hm
  have ⟨hs,hw⟩ := h i m hm
  exact ⟨fun j hj => ⟨by have := (hs j hj).1; omega,(hs j hj).2⟩,hw⟩

theorem Good.vanish (h : Good n c) {a : ℕ} (ha : n ≤ a)
    {m : Mon} (hm : m a ≠ 0) (i : Fin d) : coeff m (c i) = 0 :=
  by_contra fun h' => ha.not_gt (((h i m h').1 a hm).1)

theorem Good.fresh (h : Good n c) (a : ℕ) (ha : n ≤ a) (ha' : a < n+2) :
    Good (n+2) (fun i => X a * c i) := by
  intro i m hm
  simp only [coeff_X_mul'] at hm ⊢
  split_ifs at hm with hh
  · simp only [hh,if_true]
    obtain ⟨hs,hw⟩ := h i _ hm
    refine ⟨?_,hw⟩
    intro j hj
    by_cases he : a = j
    · subst j
      refine ⟨ha',?_⟩
      have hh' := fun hc => (hs a hc).1
      simp only [Finsupp.tsub_apply,Finsupp.single_apply,↓reduceIte] at hh'
      omega
    · have hh' : (m - Finsupp.single a 1 : Mon) j ≠ 0 := by
        simpa [Finsupp.single_apply,he] using hj
      have hval := hs j hh'
      simp only [Finsupp.tsub_apply,Finsupp.single_apply,he,if_false,tsub_zero] at hval
      omega
  · exact (hm rfl).elim

theorem Good.scale (h : Good n c) (z : ℤ) :
    Good n (fun i => C z * c i) := by
  intro i m hm
  simp only [coeff_C_mul,mul_ne_zero_iff] at hm ⊢
  exact ⟨(h i m hm.2).1,fun j => ⟨hm.1,(h i m hm.2).2 j⟩⟩

theorem Good.disjoint (hc : Good n c) (he : Good n e)
    (hd : ∀ i m, coeff m (c i) ≠ 0 → coeff m (e i) = 0) :
    Good n (fun i => c i + e i) := by
  intro i m hm
  simp only [coeff_add] at hm ⊢
  by_cases h : coeff m (c i) = 0
  · rw [h,zero_add] at hm
    obtain ⟨hs,hw⟩ := he i m hm
    refine ⟨hs,fun j => ?_⟩
    have hz : coeff m (c j) = 0 := by_contra fun hh => hw j (hd j m hh)
    rw [hz,zero_add]
    exact hw j
  obtain ⟨hs,hw⟩ := hc i m h
  exact ⟨hs,fun j => by rw [hd j m (hw j),add_zero];exact hw j⟩

/-- The three terms in (3.14) have disjoint monomial supports. -/
def newLead (n : ℕ) (z : ℤ) (c e : Fin d → R) (i : Fin d) :=
  C z * (X n * c i) + (C (-z) * (X (n+1) * c i) + e i)

theorem Good.step (hc : Good n c) (he : Good n e) (z : ℤ) :
    Good (n+2) (newLead n z c e) := by
  have hv : Good (n+2) (fun i => C (-z) * (X (n+1) * c i) + e i) := by
    apply ((hc.fresh (n+1) (by omega) (by omega)).scale _).disjoint he.weaken
    intro i m h
    simp only [coeff_C_mul,coeff_X_mul',mul_ne_zero_iff] at h
    split_ifs at h with hv
    · exact he.vanish (Nat.le_succ _) (Finsupp.mem_support_iff.mp hv) i
    · exact (h.2 rfl).elim
  apply ((hc.fresh n le_rfl (by omega)).scale z).disjoint hv
  intro i m h
  simp only [coeff_C_mul,coeff_X_mul',mul_ne_zero_iff] at h
  split_ifs at h with hu
  · have hm := Finsupp.mem_support_iff.mp hu
    simp only [coeff_add,he.vanish le_rfl hm,add_zero,coeff_C_mul,coeff_X_mul']
    split
    · rw [hc.vanish (a:=n) le_rfl (by simpa [Finsupp.single_apply] using hm),mul_zero]
    · rw [mul_zero]
  · exact (h.2 rfl).elim

theorem newLead_ne {z : ℤ} (hz : z ≠ 0) (hc : Good n c) (he : Good n e)
    {i : Fin d} (hi : c i ≠ 0) : newLead n z c e i ≠ 0 := by
  by_contra h
  apply hi
  ext m
  by_contra hm
  have ht : m (n+1) = 0 := by_contra fun h' => (hc i m hm).1 (n+1) h' |>.1.not_ge (by omega)
  have hh := congrArg (coeff (Finsupp.single n 1 + m)) h
  rw [newLead,coeff_add,coeff_C_mul,coeff_X_mul,coeff_add,coeff_C_mul,coeff_X_mul',
    if_neg (by simp [Finsupp.mem_support_iff,ht]),
    he.vanish (a:=n) le_rfl (by simp),coeff_zero,mul_zero,add_zero,add_zero] at hh
  exact mul_ne_zero hz (by simpa using hm) hh

end Progressions.PET
