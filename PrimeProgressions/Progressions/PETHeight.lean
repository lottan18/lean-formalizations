import Progressions.Terminal

/-! Uniform bounds for every coefficient along a retained PET history.
The number of newly introduced parameters bounds the number of doublings.
All constants are fixed before W is chosen. -/
open Finset Polynomial PrimeLattice
noncomputable section
namespace Progressions.Reference
open PET
variable {d k m W D A B : ℕ}

def Height (B : ℕ) (q : PET.R) : Prop :=
  ∀ m : Mon, |MvPolynomial.coeff m q| ≤ (B:ℤ)

structure Control (D B : ℕ) (q : Polynomial PET.R) : Prop where
  degree : q.natDegree ≤ D
  coeff : ∀ l : ℕ, Height B (q.coeff l)

lemma Height.mono {q : PET.R} (h : Height A q) (hle : A ≤ B) : Height B q :=
  fun u => (h u).trans (by exact_mod_cast hle)

lemma Height.sub {q p : PET.R} (h : Height B q) (h' : Height B p) :
    Height (2*B) (q-p) := by
  intro u
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans ((add_le_add (h u) (h' u)).trans (by push_cast; linarith))

lemma Height.shift {q : PET.R} (h : Height B q) (n l : ℕ) :
    Height B (q * (MvPolynomial.X n)^l) := by
  induction l with
  | zero => simpa
  | succ l ih =>
    intro u
    rw [pow_succ,← mul_assoc,mul_comm _ (MvPolynomial.X n), MvPolynomial.coeff_X_mul']
    split
    · exact ih _
    · simp

lemma Height.times {q : PET.R} (h : Height B q) (a : ℕ) :
    Height (a*B) (a*q) := by
  intro u
  rw [← map_natCast (MvPolynomial.C : ℤ →+* PET.R),MvPolynomial.coeff_C_mul,
    abs_mul,Nat.abs_cast,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (h u) (by positivity)

lemma Control.sub {q p : Polynomial PET.R} (h : Control D B q) (h' : Control D B p) :
    Control D (2*B) (q-p) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le h.degree h'.degree),fun l => ?_⟩
  rw [coeff_sub]
  exact (h.coeff l).sub (h'.coeff l)

def loss (D : ℕ) := (D+1) * 2^D * 2

lemma Control.taylor_bound {p : Polynomial PET.R} (h : Control D B p) (a : ℕ) :
    Control D ((D+1)*(2^D*B)) (taylor (MvPolynomial.X a) p) := by
  refine ⟨by rw [natDegree_taylor]; exact h.degree,fun l u => ?_⟩
  rw [taylor_coeff,eval_eq_sum_range' (Nat.lt_succ_of_le
    ((natDegree_hasseDeriv_le p l).trans ((Nat.sub_le _ _).trans h.degree))),
    MvPolynomial.coeff_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hb (j : ℕ) : Height (2^D*B)
      (((hasseDeriv l) p).coeff j * MvPolynomial.X a ^ j) := by
    rw [hasseDeriv_coeff]
    apply Height.shift
    by_cases hj : j + l ≤ D
    · exact ((h.coeff _).times _).mono (Nat.mul_le_mul_right _
        ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hj)))
    rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (not_le.mp hj)),mul_zero]
    intro m
    simp
  refine (Finset.sum_le_sum (s:=range (D+1)) (fun j _ => hb j u)).trans ?_
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,le_refl]


lemma Control.mono {p : Polynomial PET.R} (h : Control D A p) (hle : A ≤ B) : Control D B p :=
  ⟨h.degree,fun j => (h.coeff j).mono hle⟩

def startBound (P : Family d k) :=
  univ.sup (fun x : Fin k × Fin d × Fin (commonPolynomialDegree P + 1) =>
    ((P x.1 x.2.1).coeff x.2.2.val).natAbs)

lemma input_bound (P : Family d k) (j : Fin k) (i : Fin d) (l : ℕ) :
    |(P j i).coeff l| ≤ (startBound P : ℤ) := by
  by_cases h : l ≤ commonPolynomialDegree P
  · rw [← Int.natCast_natAbs]
    apply Int.ofNat_le.mpr
    exact le_sup (f:=fun x : Fin k × Fin d × Fin (commonPolynomialDegree P+1) =>
      ((P x.1 x.2.1).coeff x.2.2.val).natAbs)
      (mem_univ (j,i,⟨l,Nat.lt_succ_of_le h⟩))
  rw [coeff_eq_zero_of_natDegree_lt
    ((natDegree_le_commonPolynomialDegree P j i).trans_lt (not_le.mp h))]
  simp

lemma initial_control (P : Family d k) (hw : 0 < W) (j : Fin k) (i : Fin d) :
    Control (commonPolynomialDegree P) (startBound P * W^commonPolynomialDegree P)
      (initial P W j i) := by
  have he (l : ℕ) : (initial P W j i).coeff (l+1) =
      MvPolynomial.C ((P j i).coeff (l+1)*(W:ℤ)^l) := by
    simp only [initial,rescale,coeff_map,coeff_mul_X,comp_C_mul_X_coeff,coeff_divX]
  have hd : (initial P W j i).natDegree ≤ commonPolynomialDegree P := by
    rw [natDegree_le_iff_coeff_eq_zero]
    rintro (_|l) hl
    · omega
    rw [he,coeff_eq_zero_of_natDegree_lt
      ((natDegree_le_commonPolynomialDegree P j i).trans_lt hl),zero_mul,map_zero]
  refine ⟨hd,?_⟩
  rintro (_|l) u
  · simp [initial,coeff_zero_eq_eval_zero]; positivity
  by_cases hl : l+1 ≤ commonPolynomialDegree P
  · rw [he,MvPolynomial.coeff_C]
    split
    · rw [abs_mul,abs_pow,Nat.abs_cast,Nat.cast_mul,Nat.cast_pow]
      exact mul_le_mul (input_bound P j i _) (by exact_mod_cast Nat.pow_le_pow_right hw ((Nat.le_succ l).trans hl)) (by positivity) (by positivity)
    · simp; positivity
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (not_le.mp hl))]
  simp; positivity

def coefficientBound (P : Family d k) (m W : ℕ) :=
  loss (commonPolynomialDegree P)^m * (startBound P * W ^ commonPolynomialDegree P)

lemma bound_grow (P : Family d k) {a b : ℕ} (h : a ≤ b) :
    coefficientBound P a W ≤ coefficientBound P b W :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold loss; positivity) h)

theorem History.control {ι : Type} {P : Family d k} {p : ι → Y d}
    (h : History P W m p) (hw : 0 < W) :
    ∀ j i, Control (commonPolynomialDegree P) (coefficientBound P m W) (p j i) := by
  induction h with
  | start =>
    intro j i
    simpa [coefficientBound] using initial_control P hw j i
  | extend _ hr ih => exact fun j i => (ih j i).mono (bound_grow P hr)
  | @step n ι κ p _ a f ih =>
    intro j i
    apply Control.mono (((ih (f j).1 i).sub (ih a i)).taylor_bound
      (if (f j).2 then n+1 else n))
    refine le_trans ?_ (bound_grow P (W:=W) (show n+1 ≤ n+2 by omega))
    unfold coefficientBound
    rw [pow_succ]
    unfold loss
    exact le_of_eq (by ring)


def exponent (P : Family d k) (m : ℕ) : ℕ :=
  2 * loss (commonPolynomialDegree P)^m * startBound P + commonPolynomialDegree P

lemma bound_le_power (P : Family d k) (m : ℕ) (hw : 1 < W) :
    2 * coefficientBound P m W ≤ W ^ exponent P m := by
  unfold coefficientBound exponent
  rw [pow_add,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hw).le

/-- Uniform for all possible pivot histories of the given length and
all selected coefficients. This includes padding by the unit direction. -/
theorem Produced.small {s : ℕ} {Q : Slopes s d} {P : Family d k}
    (h : Produced P W m Q) (hw : 1 < W) :
    ∀ j i, Height (W^exponent P m) (Q j i) := by
  intro j i
  rcases h j with hj | ⟨ι,p,a,b,hh,_,he⟩
  · rw [hj]
    intro u
    have hp : (1:ℤ) ≤ ↑(W ^ exponent P m) := by
      exact_mod_cast Nat.one_le_pow _ W (by omega)
    rw [MvPolynomial.coeff_one]
    split <;> simp only [abs_one,abs_zero] <;> omega
  rw [he]
  have hq := hh.control (by omega)
  exact (((hq a i).sub (hq b i)).coeff 1).mono (bound_le_power P m hw)

theorem Produced.admissible {s : ℕ} {Q : Slopes s d} {P : Family d k}
    (h : Produced P W m Q) (hp : generalPosition P) (hw : 1 < W)
    (hne : ∀ j, ∃ i, Q j i ≠ 0) :
    Eligible m (W ^ exponent P m) Q :=
  h.eligible hp (by omega) hne (h.small hw)

end Progressions.Reference

