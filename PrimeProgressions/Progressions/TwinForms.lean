import Progressions.FormsInput

/-! # Generalized twins §§4–6, scalar forms
Keep the integer b+h, including its carry when b+h exceeds W.
Tao–Ziegler A.1 requires nonconstant pairwise differences. This
condition needs attention for a tuple of several h at the same vertex.
The twin correlation estimate groups those entries at each vertex. -/
noncomputable section
open Finset PrimeLattice.IndependentBases PrimeLattice.TerminalBoxes
  PrimeLattice.BoxDuals
namespace Progressions.Twins.TwinForms
variable {T U : Type*} [Fintype T] {N : ℕ} [NeZero N]
  {W : ℕ} {H : Finset ℕ} {χ : ℝ → ℝ} {η γ : ℝ} {b : Vec 1}

def scalarAt (a : T → U → Box 1 N) (H : Finset ℕ) (χ : ℝ → ℝ)
    (W : ℕ) (η : ℝ) (b : Vec 1) (S : Finset U) (t : T) : ℝ :=
  average fun x : ZMod N => ∏ v ∈ S, ∏ h ∈ H,
    localWeight χ W ((N:ℝ)^η) (W * (x + a t v 0).val + b 0 + h)

def scalar (a : T → U → Box 1 N) (H : Finset ℕ) (χ : ℝ → ℝ)
    (W : ℕ) (η : ℝ) (b : Vec 1) (S : Finset U) : ℝ :=
  average (scalarAt a H χ W η b S)

omit [Fintype T] [NeZero N] in
theorem vertex (x : Box 1 N) :
    majorant H χ W η b x =
      ∏ h ∈ H, localWeight χ W ((N:ℝ)^η) (W * (x 0).val + b 0 + h) := by
  rw [majorant,Fin.prod_univ_one]
  rfl

/-- Exact reduction of each subproduct to one scalar base variable. -/
theorem subproduct_eq (a : T → U → Box 1 N) (S : Finset U) :
    Forms.subproduct a (majorant H χ W η b) S = scalar a H χ W η b S := by
  unfold Forms.subproduct scalar
  congr 1
  funext t
  simp only [vertex,Pi.add_apply]
  exact average_equiv (Equiv.funUnique (Fin 1) (ZMod N)) (fun x => ∏ v ∈ S, ∏ h ∈ H,
    localWeight χ W ((N:ℝ)^η) (W * (x + a t v 0).val + b 0 + h))

/-- Flattening the product gives precisely the vertices paired with shifts in H. -/
theorem flattened (a : T → U → Box 1 N) (S : Finset U) :
    Forms.subproduct a (majorant H χ W η b) S =
      average fun t => average fun x : ZMod N => ∏ vh ∈ S ×ˢ H,
        localWeight χ W ((N:ℝ)^η) (W * (x + a t vh.1 0).val + (b 0 + vh.2)) := by
  rw [subproduct_eq,scalar]
  congr 1
  funext t
  simp only [scalarAt,prod_product,Nat.add_assoc]

theorem uniform_iff (a : T → U → Box 1 N) :
    Forms.Uniform a (majorant H χ W η b) γ ↔
      ∀ S : Finset U, |scalar a H χ W η b S - 1| ≤ γ := by
  simp only [Forms.Uniform,subproduct_eq]

theorem uniform_of_scalar (a : T → U → Box 1 N)
    (h : ∀ S : Finset U,
      |(average fun t => average fun x : ZMod N => ∏ v ∈ S, ∏ h ∈ H,
        localWeight χ W ((N:ℝ)^η) (W * (x + a t v 0).val + b 0 + h)) - 1| ≤ γ) :
    Forms.Uniform a (majorant H χ W η b) γ := (uniform_iff a).mpr h

/-- A scalar correlation estimate for each shift vector and an averaged
bound for its error imply the required condition for all subproducts. -/
theorem uniform_of_correlation [Nonempty T] (a : T → U → Box 1 N)
    (err : Finset U → T → ℝ)
    (hcor : ∀ S t, |scalarAt a H χ W η b S t - 1| ≤ err S t)
    (hav : ∀ S, average (err S) ≤ γ) :
    Forms.Uniform a (majorant H χ W η b) γ := by
  rw [uniform_iff]
  intro S
  have he : (scalar a H χ W η b S - 1) =
      average (fun t => scalarAt a H χ W η b S t - 1) := by
    rw [scalar]
    have hu := average_const (X:=T) 1
    unfold average at hu ⊢
    rw [sum_sub_distrib,sub_div,hu]
  rw [he]
  exact (abs_average_le_average_abs _).trans ((average_mono (hcor S)).trans (hav S))

theorem shifted_coprime (hb : b ∈ residues 1 H W) {h : ℕ} (hh : h ∈ H) :
    Nat.Coprime (b 0+h) W := by
  have he : b 0 ∈ allowed H W := Fintype.mem_piFinset.mp hb 0
  exact Nat.Coprime.symm (Nat.coprime_of_dvd (fun p hp hd => (allowed_mem.mp he).2 p hp hd h hh))

/-- The bad-prime condition from Proposition 5.1, before averaging in §6. -/
def collision (p W b : ℕ) (r : U → ℤ) (v v' : U) (h h' : ℕ) :=
  (p:ℤ) ∣ ((W:ℤ) * r v + b + h) - ((W:ℤ) * r v' + b + h')

theorem collision_iff {p b : ℕ} (r : U → ℤ) (v v' : U) (h h' : ℕ) :
    collision p W b r v v' h h' ↔
      (p:ℤ) ∣ (W:ℤ) * (r v-r v') + (h:ℤ) - h' := by
  unfold collision
  rw [show (W:ℤ) * r v + b + h - ((W:ℤ) * r v' + b + h') =
      (W:ℤ) * (r v-r v') + h - h' by ring]

/-- At a fixed vertex the difference is a constant. For primes above the
tuple diameter, only identical shifts collide there. -/
theorem same_vertex {p b h h' : ℕ} (r : U → ℤ) (v : U)
    (hsmall : ((h:ℤ)-h').natAbs < p) :
    collision p W b r v v h h' ↔ h = h' := by
  rw [collision_iff,sub_self,mul_zero,zero_add]
  constructor
  · intro hd
    have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hsmall)
    omega
  · rintro rfl
    rw [sub_self]
    exact dvd_zero _

/-- This is the deletion of same-vertex pairs in Proposition 6.1. -/
theorem bad_pair_iff {p b : ℕ} (r : U → ℤ) (S : Finset U)
    (hsmall : ∀ h ∈ H, ∀ h' ∈ H, ((h:ℤ)-h').natAbs < p) :
    (∃ v ∈ S, ∃ v' ∈ S, ∃ h ∈ H, ∃ h' ∈ H,
      (v,h) ≠ (v',h') ∧ collision p W b r v v' h h') ↔
    (∃ v ∈ S, ∃ v' ∈ S, ∃ h ∈ H, ∃ h' ∈ H,
      v ≠ v' ∧ (p:ℤ) ∣ (W:ℤ) * (r v-r v') + (h:ℤ) - h') := by
  constructor
  · rintro ⟨v,hv,v',hv',h,hh,h',hh',hne,hc⟩
    refine ⟨v,hv,v',hv',h,hh,h',hh',?_,(collision_iff _ _ _ _ _).mp hc⟩
    rintro rfl
    exact hne (congrArg (Prod.mk v) ((same_vertex r v (hsmall h hh h' hh')).mp hc))
  · rintro ⟨v,hv,v',hv',h,hh,h',hh',hne,hc⟩
    exact ⟨v,hv,v',hv',h,hh,h',hh',fun e => hne (congrArg Prod.fst e),
      (collision_iff _ _ _ _ _).mpr hc⟩

end Progressions.Twins.TwinForms
