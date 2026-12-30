module
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rational approximants on the simplex minor arcs

Lott, Magyar and Ponagandla, arXiv:2609.13126v4, §7.2. Frequencies are
real representatives of the edge coordinates of the torus.
-/

public section

namespace LottTheorems.Simplex

open Finset CircleMethod

/-- Simultaneous major arcs, as characterized before Proposition 7.1. -/
def JointMajorArc {L : ℕ} (Q R : ℝ) (β : Fin L → ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q ∧ ∀ e, Real.distInt (q * β e) ≤ Q / R^2

/-- A common small denominator would put the entire frequency vector on a major arc.
The factor of two accounts for the crossing-edge phase -2β. -/
theorem jointMajorArc_of_small_denominators {L : ℕ} (β : Fin L → ℝ) (r : Fin L → ℚ)
    {Q R P H : ℝ} (hL : 0 < L) (hR : 0 < R) (hRP : R ≤ P) (hH : 0 < H)
    (hQ : 2 * H^L ≤ Q) (hr : ∀ e, ((r e).den : ℝ) ≤ H)
    (herror : ∀ e, |(-2 * β e) - (r e : ℝ)| ≤ H / (((r e).den : ℝ) * P^2)) :
    JointMajorArc Q R β := by
  classical
  let d : Fin L → ℕ := fun e ↦ (r e).den
  let D := ∏ e, d e
  have hd (e : Fin L) : 0 < d e := (r e).pos
  have hD : 0 < D := Finset.prod_pos fun e _ ↦ hd e
  have hP := hR.trans_le hRP
  have hDle : (D : ℝ) ≤ H^L := by
    simp only [D, Nat.cast_prod]
    simpa [d] using Finset.prod_le_prod (s := Finset.univ) (fun e _ ↦ Nat.cast_nonneg (d e)) (fun e _ ↦ hr e)
  refine ⟨2*D, by positivity, ?_, ?_⟩
  · push_cast
    linarith
  intro e
  let s := ∏ f ∈ univ.erase e, d f
  have hse : s * d e = D := prod_erase_mul _ _ (mem_univ _)
  have hseR : (s : ℝ) * (d e : ℝ) = D := by exact_mod_cast hse
  have hdpos : (0 : ℝ) < d e := by exact_mod_cast hd e
  have hsH : (s : ℝ) * H ≤ H^L := by
    have hs : (s : ℝ) ≤ ∏ _f ∈ univ.erase e, H := by
      simp only [s, Nat.cast_prod]
      exact prod_le_prod (fun f _ ↦ Nat.cast_nonneg (d f)) (fun f _ ↦ hr f)
    refine (mul_le_mul_of_nonneg_right hs hH.le).trans_eq ?_
    simpa using prod_erase_mul (univ : Finset (Fin L)) (fun _ ↦ H) (mem_univ e)
  have heq : (((2 * D : ℕ) : ℝ) * β e - ((-(s : ℤ) * (r e).num : ℤ) : ℝ)) =
      -((s : ℝ) * (d e : ℝ)) * ((-2 * β e) - (r e : ℝ)) := by
    rw [Rat.cast_def]
    change (↑(2 * D) : ℝ) * β e - ↑(-↑s * (r e).num : ℤ) =
      -(↑s * ↑(d e)) * (-2 * β e - ↑(r e).num / ↑(d e))
    push_cast
    rw [← hseR]
    field_simp [hdpos.ne'] <;> ring
  calc
    _ ≤ _ := Real.distInt_le_abs_sub_int _ (-(s : ℤ) * (r e).num)
    _ = (s : ℝ) * (d e : ℝ) * |(-2 * β e) - (r e : ℝ)| := by
      rw [heq, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (s : ℝ) * (d e : ℝ))]
    _ ≤ (s : ℝ) * (d e : ℝ) * (H / ((d e : ℝ) * P^2)) :=
      mul_le_mul_of_nonneg_left (herror e) (by positivity)
    _ = (s : ℝ) * H/P^2 := by field_simp [hdpos.ne', hP.ne']
    _ ≤ H^L/P^2 := div_le_div_of_nonneg_right hsH (sq_nonneg _)
    _ ≤ Q/R^2 := div_le_div₀ (by linarith [pow_pos hH L]) (by linarith [pow_pos hH L]) (sq_pos_of_pos hR)
      (pow_le_pow_left₀ hR.le hRP 2)

/-- On a minor arc at least one crossing frequency has a reduced rational approximant
with denominator strictly above H, as in the first paragraph of the proof of Lemma 4.2. -/
theorem exists_large_edge_denominator {L : ℕ} (β : Fin L → ℝ) {Q R P H : ℝ}
    (hL : 0 < L) (hR : 1 ≤ R) (hRP : R ≤ P) (hH : 0 < H) (hHP : H ≤ P)
    (hQ : 2 * H^L ≤ Q) (hminor : ¬ JointMajorArc Q R β) :
    ∃ (e : Fin L) (r : ℚ), H < (r.den : ℝ) ∧ (r.den : ℝ) ≤ P^2/H ∧
      |(-2 * β e) - (r : ℝ)| ≤ 1 / (r.den : ℝ)^2 := by
  have hP : 1 ≤ P := hR.trans hRP
  have hPpos : 0 < P := by linarith
  let K := P^2/H
  have hK : 1 ≤ K := (one_le_div hH).mpr (by nlinarith)
  have ht (e : Fin L) : ∃ r : ℚ, (r.den : ℝ) ≤ K ∧
      |(-2 * β e) - (r : ℝ)| ≤ 1/(K*(r.den : ℝ)) := by
    obtain ⟨r, he, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le (-2 * β e) (Nat.floor_pos.mpr hK)
    have hr : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    refine ⟨r, (Nat.cast_le.mpr hd).trans (Nat.floor_le (by linarith)), he.trans ?_⟩
    exact one_div_le_one_div_of_le (by positivity : 0 < K*(r.den : ℝ))
      (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one K).le hr.le)
  choose r hdr herr using ht
  by_contra! hn
  apply hminor
  apply jointMajorArc_of_small_denominators β r hL (by linarith) hRP hH hQ
  · intro e
    have hr : (0 : ℝ) < (r e).den := by exact_mod_cast (r e).pos
    by_contra! h
    have := hn e (r e) h (hdr e)
    have hb : ((r e).den : ℝ)^2 ≤ K*(r e).den := by
      simpa [sq] using mul_le_mul_of_nonneg_right (hdr e) hr.le
    exact this.not_ge ((herr e).trans (one_div_le_one_div_of_le (sq_pos_of_pos hr) hb))
  · intro e
    refine (herr e).trans_eq ?_
    dsimp [K]
    field_simp

/-- Multiplication by an integer is Lipschitz for distance to the nearest integer. -/
private theorem edge_distInt_mul (h : ℤ) (t : ℝ) :
    Real.distInt (h * t) ≤ |(h:ℝ)| * Real.distInt t := by
  obtain ⟨m,hm⟩ := Real.exists_int_distInt_eq t
  rw [hm,← abs_mul,mul_sub,← Int.cast_mul]
  exact Real.distInt_le_abs_sub_int _ (h*m)

/-- The nondivisibility argument of §7.2. Compare the rational separation
step in PaperLib, FareyArcs.ReciprocalSum. -/
private theorem edge_rational_distance {q : ℕ} {a h : ℤ}
    (hq : 8 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hne : h ≠ 0) (hd : h.natAbs ≤ q/8) :
    1/(q:ℝ) ≤ Real.distInt ((h:ℝ) * ((a:ℝ)/q)) := by
  have hp : (0:ℝ) < q := by positivity
  have hnd : ¬ (q:ℤ) ∣ h * a := by
    intro hdiv
    have hh : (q:ℤ) ∣ h := hcop.symm.dvd_of_dvd_mul_left (mul_comm h a ▸ hdiv)
    have hn : q ∣ h.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hh
    have := Nat.le_of_dvd (by omega : 0 < h.natAbs) hn
    omega
  obtain ⟨m,hm⟩ := Real.exists_int_distInt_eq ((h:ℝ) * ((a:ℝ)/q))
  have hnum : h*a - q*m ≠ 0 := fun he => hnd ⟨m,sub_eq_zero.mp he⟩
  have he : (h:ℝ) * ((a:ℝ)/q) - m = ((h*a - q*m:ℤ):ℝ) / q := by
    push_cast
    field_simp
  rw [hm,he,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hnum) hp.le

/-- On a block of diameter at most q/8 the rational frequencies are
1/q-separated. The perturbation costs at most 1/(8q) on the circle. -/
theorem edge_block_separated {q : ℕ} {a u v : ℤ} {ξ : ℝ}
    (hq : 8 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hξ : Real.distInt (ξ - (a:ℝ)/q) ≤ 1/(q:ℝ)^2)
    (hne : u ≠ v) (hd : (u-v).natAbs ≤ q/8) (m : ℤ) :
    7/(8*(q : ℝ)) ≤ |ξ*(u : ℝ) - ξ*(v : ℝ) - m| := by
  let h := u-v
  have hp : (0:ℝ) < q := by positivity
  have hh : |(h:ℝ)| ≤ (q:ℝ)/8 := by
    have hc : 8 * (h.natAbs:ℝ) ≤ q := by
      exact_mod_cast (show 8 * h.natAbs ≤ q by dsimp [h]; omega)
    rw [Nat.cast_natAbs,Int.cast_abs] at hc
    linarith
  have herr : Real.distInt ((h:ℝ) * (ξ - (a:ℝ)/q)) ≤ 1/(8*(q:ℝ)) := by
    apply (edge_distInt_mul h _).trans
    calc
      _ ≤ ((q:ℝ)/8) * (1/(q:ℝ)^2) := mul_le_mul hh hξ (Real.distInt_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hrat := edge_rational_distance hq hcop (sub_ne_zero.mpr hne) hd
  have htri := Real.distInt_add_le ((h:ℝ)*ξ) (-((h:ℝ)*(ξ - (a:ℝ)/q)))
  rw [Real.distInt_neg,show (h:ℝ)*ξ + -((h:ℝ)*(ξ - (a:ℝ)/q)) =
    (h:ℝ)*((a:ℝ)/q) by ring] at htri
  have hs : 1/(q:ℝ) - 1/(8*(q:ℝ)) = 7/(8*(q:ℝ)) := by field_simp; ring
  calc
    _ ≤ Real.distInt ((h:ℝ)*ξ) := by linarith
    _ ≤ _ := Real.distInt_le_abs_sub_int _ m
    _ = _ := by congr 1; dsimp [h]; push_cast; ring

end LottTheorems.Simplex
