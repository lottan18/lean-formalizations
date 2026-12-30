import Progressions.Grid
import Progressions.Reduction
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Field

/-! Varnavides averaging on a fixed digit grid. A finite recurrence witness
for the original coefficient grid works for every W and every ambient modulus. -/
open Filter Finset PrimeLattice
noncomputable section
namespace Progressions

def GridInput : Prop :=
  ∀ d D k : ℕ, ∀ c : Fin k → GridIndex d D, ∀ ρ : ℝ, 0 < ρ →
    ∃ m : ℕ, 0 < m ∧ PolynomialGridRecurrence m ρ c

variable {d k D N W m : ℕ} {P : Family d k} {δ : ℝ}

def transport (W r N : ℕ) (z : GridIndex d D) : Box d N :=
  fun i => (gridSum (W:ℤ) (r:ℤ) (z i) : ZMod N)

def coeffs (P : Family d k) : Fin k → GridIndex d (commonPolynomialDegree P) :=
  fun j i h => (P j i).coeff (h.val+1)

theorem transport_shift (hp : Vanishes P) (hw : 0 < W)
    (r t : ℕ) (z : GridIndex d (commonPolynomialDegree P)) (j : Fin k) :
    transport W r N (gridShift z (coeffs P j) (t:ℤ)) =
      transport W r N z + shift P W N (r*t) j := by
  funext i
  have h := grid_lift (W:ℤ) (r:ℤ) (t:ℤ) (z i) (coeffs P j i)
  change (W:ℤ) * (gridSum _ _ (gridShift z (coeffs P j) (t:ℤ) i) - _) = _ at h
  have hc : coefficientPolynomial (coeffs P j i) = P j i :=
    common_coefficient_representation P hp j i
  rw [hc,mul_assoc,← Nat.cast_mul,← Nat.cast_mul,← rescale_spec W _ (hp j i)] at h
  have he := sub_eq_iff_eq_add'.mp (mul_left_cancel₀
    (by exact_mod_cast hw.ne' : (W:ℤ) ≠ 0) h)
  simp only [transport,Pi.add_apply,shift,he,Int.cast_add]

abbrev AllSets (d D m : ℕ) := Finset (DigitGrid d D m)

structure Choices (c : Fin k → GridIndex d D) (m : ℕ) (ρ : ℝ) where
  z : AllSets d D m → GridIndex d D
  t : AllSets d D m → ℕ
  pos : ∀ E, 0 < t E
  realize : ∀ E, ρ * (Fintype.card (DigitGrid d D m) : ℝ) ≤ E.card →
    ∀ j, ∃ v ∈ E, gridEmbed v = gridShift (z E) (c j) (t E : ℤ)

theorem make_choices {ρ : ℝ} {c : Fin k → GridIndex d D}
    (h : PolynomialGridRecurrence m ρ c) : Nonempty (Choices c m ρ) := by
  classical
  have aux (E : AllSets d D m) :
      ∃ z : GridIndex d D, ∃ t : ℕ, 0 < t ∧
      (ρ * (Fintype.card (DigitGrid d D m) : ℝ) ≤ E.card →
        ∀ j, ∃ v ∈ E, gridEmbed v = gridShift z (c j) (t : ℤ)) := by
    by_cases hE : ρ * (Fintype.card (DigitGrid d D m) : ℝ) ≤ E.card
    · obtain ⟨z,t,ht,hz⟩ := h E hE
      exact ⟨z,t,ht,fun _ => hz⟩
    · exact ⟨0,1,Nat.one_pos,fun he => (hE he).elim⟩
  choose z t ht hz using aux
  exact ⟨⟨z,t,ht,hz⟩⟩

def productAt (P : Family d k) (W y : ℕ) (g : Box d N → ℝ) (x : Box d N) :=
  ∏ j, g (x + shift P W N y j)

theorem pullback_bound (hp : Vanishes P) (hw : 0 < W) (hδ : 0 < δ)
    [NeZero m] (C : Choices (coeffs P) m (δ/4))
    (g : Box d N → ℝ) (hg : Bounded g (fun _ => 1)) (r : ℕ) (x : Box d N) :
    let J := DigitGrid d (commonPolynomialDegree P) m
    let f : J → ℝ := fun v => g (x + transport W r N (gridEmbed v))
    (δ/4)^k * ((∑ v, f v) / Fintype.card J - δ/2) ≤
      ∑ E, productAt P W (r*C.t E) g (x + transport W r N (C.z E)) := by
  classical
  intro J f
  let h (E) := productAt P W (r*C.t E) g (x + transport W r N (C.z E))
  have hn (E) : 0 ≤ h E := prod_nonneg (fun j _ => (hg _).1)
  have hJ : (0:ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hmean : (∑ v, f v) / Fintype.card J ≤ δ/2
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hmean))
      (sum_nonneg fun E _ => hn E)
  let E : Finset J := univ.filter (fun v => δ/4 ≤ f v)
  have hmax : (∑ v, f v) ≤ Fintype.card J := by
    simpa using (sum_le_sum (s:=univ) (fun v _ => show f v ≤ 1 from (hg _).2))
  have he : δ/4 * (Fintype.card J:ℝ) ≤ E.card := by
    have hi : (∑ v, f v) ≤ ∑ v : J, (δ/4 + if v ∈ E then 1 else 0) := by
      refine sum_le_sum (fun v _ => ?_)
      split
      · linarith [show f v ≤ 1 from (hg _).2]
      · next hnot =>
        have hh : ¬ δ/4 ≤ f v := by simpa [E] using hnot
        linarith
    rw [sum_add_distrib] at hi
    simp at hi
    linarith [(lt_div_iff₀ hJ).mp (lt_of_not_ge hmean)]
  have hprod : (δ/4)^k ≤ h E := by
    rw [← Fintype.card_fin k, ← card_univ, ← prod_const]
    refine prod_le_prod (fun j _ => by positivity) fun j _ => ?_
    obtain ⟨v,hv,heq⟩ := C.realize E he j
    have ho : δ/4 ≤ f v := (mem_filter.mp hv).2
    unfold f at ho
    rw [heq,transport_shift hp hw,← add_assoc] at ho
    exact ho
  have hm : (∑ v, f v) / Fintype.card J - δ/2 ≤ 1 := by
    linarith [(div_le_one hJ).mpr hmax]
  exact (mul_le_of_le_one_right (by positivity) hm).trans
    (hprod.trans (single_le_sum (f:=h) (fun E _ => hn E) (mem_univ E)))

end Progressions
