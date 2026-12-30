import Progressions.Mertens
import Progressions.Earlier.BoxDuals
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-! A residue bound on a translated rectangle. Each coordinate is encoded
by its residue and its quotient. This keeps track of unequal lengths and
incomplete residue classes without changing any polynomial coefficients. -/

open Finset Real PrimeLattice.IndependentBases PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BadPrime
open PrimeBounds

open MvPolynomial
variable {n p m H D : ℕ}

abbrev Values (M : Fin n → ℕ) := (j : Fin n) → Fin (M j)

def point {M : Fin n → ℕ} (a : Fin n → ℤ) (x : Values M) (j : Fin n) :=
  a j + (x j).val

def residues (p m : ℕ) (a : ℤ) : Finset (ZMod p) :=
  (range (min p m)).image (fun t : ℕ => (a : ZMod p) + t)

theorem residues_card [NeZero p] (m : ℕ) (a : ℤ) :
    (residues p m a).card = min p m := by
  unfold residues
  rw [card_image_of_injOn,card_range]
  intro r hr s hs he
  have h : (r : ZMod p) = s := add_left_cancel he
  have h₁ := lt_of_lt_of_le (mem_range.mp hr) (min_le_left _ _)
  have h₂ := lt_of_lt_of_le (mem_range.mp hs) (min_le_left _ _)
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt h₁ h₂

theorem residues_mem [NeZero p] (a : ℤ) (t : Fin m) :
    ((a + (t.val:ℤ) : ℤ) : ZMod p) ∈ residues p m a := by
  apply mem_image.mpr
  refine ⟨t.val % p,mem_range.mpr (lt_min (Nat.mod_lt _ (NeZero.pos p))
    ((Nat.mod_le _ _).trans_lt t.isLt)),?_⟩
  rw [ZMod.natCast_mod,Int.cast_add,Int.cast_natCast]

def key (p : ℕ) {M : Fin n → ℕ} (a : Fin n → ℤ) (x : Values M) :
    (Fin n → ZMod p) × Values (fun j => M j / p + 1) :=
  (fun j => (point a x j : ZMod p),fun j => ⟨(x j).val / p,
    Nat.lt_succ_of_le (Nat.div_le_div_right (x j).isLt.le)⟩)

theorem key_injective (p : ℕ) (M : Fin n → ℕ) (a : Fin n → ℤ) :
    Function.Injective (key p (M := M) a) := by
  intro x y h
  funext j
  apply Fin.ext
  have he := congrFun (congrArg Prod.fst h) j
  simp only [key,point,Int.cast_add,Int.cast_natCast,add_right_inj] at he
  have hr : (x j).val % p = (y j).val % p :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  have hq : (x j).val / p = (y j).val / p :=
    congrArg Fin.val (congrFun (congrArg Prod.snd h) j)
  exact (Nat.mod_add_div _ p).symm.trans (by rw [hr,hq,Nat.mod_add_div])

def reduction (p : ℕ) (Q : MvPolynomial (Fin n) ℤ) :=
  MvPolynomial.map (Int.castRingHom (ZMod p)) Q

theorem reduction_ne {Q : MvPolynomial (Fin n) ℤ} {r : Fin n →₀ ℕ}
    (h : ¬ (p:ℤ) ∣ coeff r Q) : reduction p Q ≠ 0 := by
  intro hz
  apply h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom (ZMod p) (coeff r Q) = 0
  rw [← coeff_map]
  exact (congrArg (coeff r) hz).trans (coeff_zero _)

theorem reduction_eval {Q : MvPolynomial (Fin n) ℤ} (x : Fin n → ℤ)
    (h : (p:ℤ) ∣ eval x Q) : eval (fun j => (x j : ZMod p)) (reduction p Q) = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  change Int.castRingHom (ZMod p) (eval x Q) = 0 at h
  rw [eval₂_comp] at h
  rw [reduction,eval_map]
  exact h

def roots [NeZero p] (Q : MvPolynomial (Fin n) ℤ) (M : Fin n → ℕ) (a : Fin n → ℤ) :=
  (Fintype.piFinset fun j => residues p (M j) (a j)).filter
    (fun z => eval z (reduction p Q) = 0)

theorem roots_bound [Fact p.Prime] {Q : MvPolynomial (Fin n) ℤ} (hp : reduction p Q ≠ 0)
    (hD : Q.totalDegree ≤ D) (hH : 0 < H) {M : Fin n → ℕ} (hM : ∀ j, H ≤ M j)
    (a : Fin n → ℤ) :
    (roots (p := p) Q M a).card * min p H ≤ D * ∏ j, min p (M j) := by
  let S := fun j => residues p (M j) (a j)
  have hS (j) : (S j).card = min p (M j) := residues_card _ _
  have hm : 0 < min p H := lt_min (NeZero.pos _) hH
  have hmin (j) : min p H ≤ (S j).card := by
    rw [hS]
    exact min_le_min_left _ (hM j)
  have hb : ((roots (p := p) Q M a).card : ℚ≥0) / (∏ j, ((S j).card : ℚ≥0)) ≤
      (D : ℚ≥0) / (min p H : ℕ) := by
    apply (schwartz_zippel_sup_sum hp S).trans
    apply Finset.sup_le
    intro r hr
    have hd := (le_totalDegree (support_map_subset _ _ hr)).trans hD
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd
    calc
      _ ≤ ∑ j, (r j : ℚ≥0) / (min p H : ℕ) := by
        apply sum_le_sum
        intro j _
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Nat.cast_le.mpr (hmin j))
      _ ≤ _ := by
        rw [← sum_div,← Nat.cast_sum]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)
  have hs : 0 < ∏ j, ((S j).card : ℚ≥0) := by
    apply prod_pos
    intro j _
    exact Nat.cast_pos.mpr (hm.trans_le (hmin j))
  rw [div_le_div_iff₀ hs (by positivity)] at hb
  simp only [hS,← Nat.cast_prod,← Nat.cast_mul,Nat.cast_le] at hb
  exact hb

theorem residue_count [Fact p.Prime] {Q : MvPolynomial (Fin n) ℤ}
    (hp : reduction p Q ≠ 0) (hD : Q.totalDegree ≤ D)
    (hH : 0 < H) {M : Fin n → ℕ} (hM : ∀ j, H ≤ M j) (a : Fin n → ℤ) :
    (univ.filter (fun x : Values M => (p:ℤ) ∣ eval (point a x) Q)).card * min p H ≤
      (2^n * D) * Fintype.card (Values M) := by
  let T := Values (fun j => M j / p + 1)
  have hc : (univ.filter (fun x : Values M => (p:ℤ) ∣ eval (point a x) Q)).card ≤
      ((roots (p := p) Q M a) ×ˢ (univ : Finset T)).card := by
    apply card_le_card_of_injOn (key p a) _ (key_injective p M a).injOn
    intro x hx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
      (fun j => residues_mem (a j) (x j)),reduction_eval _ (mem_filter.mp hx).2⟩,mem_univ _⟩
  rw [card_product,card_univ] at hc
  apply (Nat.mul_le_mul_right _ hc).trans
  rw [mul_right_comm]
  apply (Nat.mul_le_mul_right _ (roots_bound hp hD hH hM a)).trans
  have hm : ∀ j, min p (M j) * (M j / p + 1) ≤ 2 * M j := by
    intro j
    rw [mul_add,mul_one,two_mul]
    exact Nat.add_le_add ((Nat.mul_le_mul_right _ (min_le_left _ _)).trans
      (Nat.mul_div_le _ _)) (min_le_right _ _)
  rw [mul_comm (2^n) D,mul_assoc,mul_assoc]
  apply Nat.mul_le_mul_left
  simp only [T,Values,Fintype.card_pi,Fintype.card_fin]
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using
    (Finset.prod_le_prod (s := univ) (fun _ _ => Nat.zero_le _) (fun j _ => hm j))

def hit (p : ℕ) (v : ℤ) : ℝ := if (p:ℤ) ∣ v then 1 else 0

/-- Uniform per-prime estimate on arbitrary translated rectangles. The
second term allows incomplete residue classes even when `p` is large. -/
theorem residue_average_of_reduction {Q : MvPolynomial (Fin n) ℤ}
    (hp : p.Prime) (hr : reduction p Q ≠ 0) (hD : Q.totalDegree ≤ D)
    (hH : 0 < H) {M : Fin n → ℕ} (hM : ∀ j, H ≤ M j) (a : Fin n → ℤ) :
    average (fun x : Values M => hit p (eval (point a x) Q)) ≤
      ((2:ℝ)^n * D) * (1/(p:ℝ) + 1/(H:ℝ)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < Fintype.card (Values M) := by
    unfold Values
    rw [Fintype.card_pi]
    exact prod_pos (fun j _ => by rw [Fintype.card_fin]; exact hH.trans_le (hM j))
  have hm := lt_min hp.pos hH
  rw [average]
  simp only [hit,sum_boole]
  apply le_trans (b := ((2:ℝ)^n * D) / (min p H : ℕ))
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast residue_count hr hD hH hM a
  · rw [← mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total p H with h|h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (by positivity)

theorem residue_average {Q : MvPolynomial (Fin n) ℤ} {r : Fin n →₀ ℕ}
    (hp : p.Prime) (hr : ¬ (p:ℤ) ∣ coeff r Q) (hD : Q.totalDegree ≤ D)
    (hH : 0 < H) {M : Fin n → ℕ} (hM : ∀ j, H ≤ M j) (a : Fin n → ℤ) :
    average (fun x : Values M => hit p (eval (point a x) Q)) ≤
      ((2:ℝ)^n * D) * (1/(p:ℝ) + 1/(H:ℝ)) :=
  residue_average_of_reduction hp (reduction_ne hr) hD hH hM a

end Progressions.BadPrime

