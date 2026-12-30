import LottTheorems.Simplex.KitaokaLocal
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination

/-! One-digit lifting of symmetric Gram conditions, with one extra diagonal
digit at two. Only the existence of dual rows over the residue field is needed. -/
namespace LottTheorems.Simplex.LocalGram
noncomputable section
open Matrix Finset

abbrev Rows (k d : ℕ) (R : Type) := Fin k → Fin d → R
abbrev Upper (k : ℕ) := Σ j : Fin k, Fin (j.val + 1)

variable {k d p b t : ℕ}

theorem twice_upper_card (k : ℕ) : Nat.card (Upper k) * 2 = k * (k+1) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
    mul_one, add_mul, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id_mul_two]
  cases k <;> simp
  ring

def left (s : Upper k) : Fin k := ⟨s.2.val, Nat.lt_of_le_of_lt
  (Nat.le_of_lt_succ s.2.isLt) s.1.isLt⟩

def pair (i j : Fin k) (h : i ≤ j) : Upper k :=
  ⟨j, ⟨i.val, Nat.lt_succ_of_le h⟩⟩

theorem left_le (s : Upper k) : left s ≤ s.1 := Nat.le_of_lt_succ s.2.isLt

def red (p : ℕ) (X : Rows k d ℤ) : Rows k d (ZMod p) := fun i a => X i a

def rep (H : Rows k d (ZMod p)) : Rows k d ℤ := fun i a => ((H i a).val : ℤ)

@[simp] theorem red_rep [NeZero p] (H : Rows k d (ZMod p)) : red p (rep H) = H := by
  funext i a
  simp [red,rep]

theorem red_dot (p : ℕ) (X Y : Rows k d ℤ) (i j : Fin k) :
    ((X i ⬝ᵥ Y j : ℤ) : ZMod p) = red p X i ⬝ᵥ red p Y j := by
  simp [dotProduct,red]

def HasDual (U : Rows k d (ZMod p)) : Prop :=
  ∃ V : Rows k d (ZMod p), ∀ i j, V i ⬝ᵥ U j = if i = j then 1 else 0

def deriv (μ : ℤ) (U H : Rows k d (ZMod p)) (s : Upper k) : ZMod p :=
  if left s = s.1 then (μ : ZMod p) * (H s.1 ⬝ᵥ U s.1)
  else H (left s) ⬝ᵥ U s.1 + H s.1 ⬝ᵥ U (left s)

theorem deriv_sub (μ : ℤ) (U H H' : Rows k d (ZMod p)) :
    deriv μ U (H - H') = deriv μ U H - deriv μ U H' := by
  funext s
  simp only [deriv, Pi.sub_apply, sub_dotProduct]
  split <;> ring

theorem rowCombination_dot {V U : Rows k d (ZMod p)}
    (h : ∀ i j, V i ⬝ᵥ U j = if i = j then 1 else 0) (a : Fin k → ZMod p) (j : Fin k) :
    (∑ i, a i • V i) ⬝ᵥ U j = a j := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum]
  change ∑ i, a i * (V i ⬝ᵥ U j) = a j
  simp [h]

/-- A symmetric defect can be corrected by changing one triangular block.
The factor μ is 2 at odd primes and 1 at the ramified prime. -/
theorem deriv_surjective {U : Rows k d (ZMod p)} {μ : ℤ}
    (hu : HasDual U) (hμ : IsUnit (μ : ZMod p)) : Function.Surjective (deriv μ U) := by
  obtain ⟨V,hV⟩ := hu
  obtain ⟨r,hr⟩ := hμ.exists_right_inv
  intro F
  let a (i j : Fin k) : ZMod p := if h : i ≤ j then
    (if i = j then r else 1) * F (pair i j h) else 0
  refine ⟨fun i => ∑ z, a i z • V z, ?_⟩
  funext s
  rw [deriv]
  have hx : pair (left s) s.1 (left_le s) = s := rfl
  by_cases he : left s = s.1
  · have hx' : pair s.1 s.1 le_rfl = s := by
      have hh (i : Fin k) (hi : i ≤ s.1) (he' : i = s.1) :
          pair s.1 s.1 le_rfl = pair i s.1 hi := by subst i; rfl
      exact (hh _ (left_le s) he).trans hx
    simp only [he, if_true, rowCombination_dot hV, a, le_refl, dite_true, hx', ← mul_assoc,
      hr, one_mul]
  · have hn := not_le.mpr (lt_of_le_of_ne (left_le s) he)
    simp only [if_neg he, rowCombination_dot hV, a, dif_pos (left_le s), hx, dif_neg hn,
      one_mul, add_zero]

/-- The diagonal is tracked b extra digits, where 2 = μ p^b and μ is a unit. -/
def Good (G : Rows k k ℤ) (p b t : ℕ) (X : Rows k d ℤ) : Prop :=
  ∀ i j, i ≤ j → (p:ℤ)^t * (if i=j then (p:ℤ)^b else 1) ∣ X i ⬝ᵥ X j - G i j

def liftRows (p t : ℕ) (X : Rows k d ℤ) (H : Rows k d (ZMod p)) : Rows k d ℤ :=
  X + ((p:ℤ)^t) • rep H

theorem red_lift_of_dvd (X : Rows k d ℤ) (H : Rows k d (ZMod p)) (a : ℕ)
    (ha : a ∣ p^t) : red a (liftRows p t X H) = red a X := by
  have h : (((p:ℤ)^t : ℤ) : ZMod a) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast ha
  funext i j
  simp only [red,liftRows,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul,
    h,zero_mul,add_zero]

theorem lift_digit_inj [NeZero p] (X : Rows k d ℤ) :
    Function.Injective (fun H => red (p^(t+1)) (liftRows p t X H)) := by
  intro H H' h
  rw [← red_rep H, ← red_rep H']
  funext i j
  have he := congrFun (congrFun h i) j
  simp only [red,liftRows,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    ZMod.intCast_eq_intCast_iff_dvd_sub,pow_succ,add_sub_add_left_eq_sub,
    ← mul_sub] at he
  rw [red,red,ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast NeZero.ne p : (p:ℤ) ≠ 0))).mp he

theorem gram_lift_sub (X : Rows k d ℤ) (H : Rows k d (ZMod p)) (i j : Fin k) (g : ℤ) :
    liftRows p t X H i ⬝ᵥ liftRows p t X H j - g =
    (X i ⬝ᵥ X j - g) + (p:ℤ)^t * (rep H i ⬝ᵥ X j + rep H j ⬝ᵥ X i) +
      ((p:ℤ)^t)^2 * (rep H i ⬝ᵥ rep H j) := by
  simp only [liftRows, Pi.add_apply, Pi.smul_apply, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (X i) (rep H j)]
  ring

/-- The quadratic remainder vanishes at the next level. Thus the extra
diagonal digit costs nothing beyond the initial residue choice. -/
theorem correction_target [NeZero p] {G : Rows k k ℤ} {μ : ℤ} {X : Rows k d ℤ}
    (hμ : (p:ℤ)^b * μ = 2) (ht : b < t) (hx : Good G p b t X) :
    ∃ F : Upper k → ZMod p, ∀ H : Rows k d (ZMod p),
      deriv μ (red p X) H = F → Good G p b (t+1) (liftRows p t X H) := by
  choose E hE using hx
  obtain ⟨q,hq⟩ := (pow_dvd_pow (p:ℤ) (show b+1 ≤ t from ht))
  rw [pow_succ] at hq
  refine ⟨fun s => -(E (left s) s.1 (left_le s) : ZMod p), ?_⟩
  intro H hH i j hij
  have h := congrFun hH (pair i j hij)
  change (if i=j then (μ:ZMod p) * (H j ⬝ᵥ red p X j)
    else H i ⬝ᵥ red p X j + H j ⬝ᵥ red p X i) = -(E i j hij : ZMod p) at h
  rw [gram_lift_sub, hE i j hij]
  by_cases he : i = j
  · subst j
    rw [if_pos rfl] at h ⊢
    have hd : (p:ℤ) ∣ E i i hij + μ * (rep H i ⬝ᵥ X i) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, red_dot,
        red_rep, h, add_neg_cancel]
    obtain ⟨r,hr⟩ := hd
    refine ⟨r + q * (rep H i ⬝ᵥ rep H i), ?_⟩
    rw [pow_succ (p:ℤ) t]
    linear_combination
      (p:ℤ)^t * (p:ℤ)^b * hr -
      (p:ℤ)^t * (rep H i ⬝ᵥ X i) * hμ +
      (p:ℤ)^t * (rep H i ⬝ᵥ rep H i) * hq
  · rw [if_neg he] at h ⊢
    have hd : (p:ℤ) ∣ E i j hij + (rep H i ⬝ᵥ X j + rep H j ⬝ᵥ X i) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_add, red_dot, red_dot,
        red_rep, h, add_neg_cancel]
    obtain ⟨r,hr⟩ := hd
    refine ⟨r + (p:ℤ)^b * q * (rep H i ⬝ᵥ rep H j), ?_⟩
    rw [pow_succ (p:ℤ) t]
    linear_combination (p:ℤ)^t * hr + (p:ℤ)^t * (rep H i ⬝ᵥ rep H j) * hq

/-- A digit is encoded by a valid correction together with the discarded
upper triangular defect. The encoding is injective. -/
theorem encode_digit [NeZero p] {G : Rows k k ℤ} {μ : ℤ} {X : Rows k d ℤ}
    (hμ : (p:ℤ)^b * μ = 2) (hu : IsUnit (μ : ZMod p)) (ht : b < t)
    (hx : Good G p b t X) (hv : HasDual (red p X)) :
    ∃ f : Rows k d (ZMod p) → Rows k d (ZMod p) × (Upper k → ZMod p),
      Function.Injective f ∧ ∀ H, Good G p b (t+1) (liftRows p t X (f H).1) := by
  obtain ⟨F,hF⟩ := correction_target hμ ht hx
  choose R hR using deriv_surjective hv hu
  let err := fun H => deriv μ (red p X) H - F
  refine ⟨fun H => (H - R (err H), err H), ?_, ?_⟩
  · intro H H' he
    obtain ⟨hl,hr⟩ := Prod.mk.inj he
    rw [hr] at hl
    exact sub_left_inj.mp hl
  · intro H
    apply hF
    change deriv μ (red p X) (H - R (err H)) = F
    rw [deriv_sub, hR, show err H = deriv μ (red p X) H - F from rfl, sub_sub_cancel]

end
end LottTheorems.Simplex.LocalGram

