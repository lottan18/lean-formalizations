import TwoSquares.Approximation

/-!
# Arithmetic means on a complete pair of spatial residue classes
The mean square of the one-dimensional Gauss factor is estimated with the
same difference-of-squares argument used in the minor arc proof.
-/
noncomputable section
namespace TwoSquares.MajorArc
open Finset Real CircleMethod Local Minor

def box (n : ℕ) := range n ×ˢ range n

def A (r : ℚ) (p : ℕ × ℕ) := arith r (normForm p)

theorem A_periodic (r : ℚ) (i j x y : ℕ) :
    A r (r.den*i+x,r.den*j+y) = A r (x,y) := by
  have : NeZero r.den := ⟨r.den_nz⟩
  unfold A arith normForm
  rw [G_char, G_char]
  simp

theorem A_sum (r : ℚ) :
    ∑ p ∈ box r.den, A r p = (r.den : ℂ)^2 * C r.den (numerator r) := by
  have hp : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_nz
  rw [C_formula, box, sum_product]
  simp only [A, arith, normForm, G, ← sum_div]
  have he : (∑ x ∈ range r.den, ∑ y ∈ range r.den, ∑ v ∈ range r.den,
      ψ r.den (numerator r * (x^2+y^2) * v^2)) =
      ∑ v ∈ range r.den, ∑ x ∈ range r.den, ∑ y ∈ range r.den,
      ψ r.den (numerator r * v^2 * (x^2+y^2)) := by
    rw [sum_comm (f := fun v x ↦ ∑ y ∈ range r.den, ψ r.den (numerator r * v^2 * (x^2+y^2)))]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun v _ ↦ sum_congr rfl fun y _ ↦ congrArg _ (by ring)
  rw [he]
  field_simp

theorem G_wave (r : ℚ) (p : ℕ × ℕ) :
    G r.den (numerator r * normForm p) =
      wave (range r.den) (fun _ ↦ 1) (exponent (r:ℝ) p.1 p.2) := by
  unfold G wave
  refine sum_congr rfl fun v _ ↦ ?_
  rw [mul_assoc, rational_phase, Complex.ofReal_one, one_mul]
  unfold normForm exponent
  push_cast
  ring_nf

def ones (_ : ℕ) : ℝ := 1

theorem G_energy (r : ℚ) :
    ∑ p ∈ box r.den, ‖G r.den (numerator r * normForm p)‖^2 =
    ∑ v ∈ range r.den, ∑ u ∈ range r.den,
      correlation (range r.den) ones ones (r : ℝ) v u := by
  simp only [G_wave, energy, one_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [box, sum_product, correlation, spatial]
  simp only [ones, one_mul]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  unfold exponent
  ring_nf

theorem G_energy_le (r : ℚ) {δ : ℝ} (hd : 0 < δ) :
    ∑ p ∈ box r.den, ‖G r.den (numerator r * normForm p)‖^2 ≤
      (r.den:ℝ)^3 + 2 * divisorLoss r.den δ *
        ((r.den:ℝ)^3 + 2 * divisorLoss r.den δ *
        (((r.den:ℝ) + 1) * (3*(r.den:ℝ)^2 + r.den * (1 + log (r.den:ℝ))))) := by
  let q := r.den
  let s := range q
  let g (n : ℕ) := ‖quad s ones (n*(r:ℝ))‖^2
  have hq : (0:ℝ) < q := by exact_mod_cast r.pos
  have hk (x : ℕ) (hx : x ∈ s) : x ≤ q := (mem_range.mp hx).le
  have hdiag (v : ℕ) (_ : v ∈ s) : correlation s ones ones (r:ℝ) v v ≤ (q:ℝ)^2 := by
    simp [correlation, spatial, ones, s, sq]
  have hoff (v : ℕ) (_ : v ∈ s) (u : ℕ) (_ : u ∈ s) (h : u < v) :
      correlation s ones ones (r:ℝ) v u ≤ g (v^2-u^2) ∧
      correlation s ones ones (r:ℝ) u v ≤ g (v^2-u^2) := by
    unfold correlation g
    rw [← neg_sub ((v : ℝ)^2), neg_mul, spatial_neg,
      Nat.cast_sub (Nat.pow_le_pow_left h.le 2)]
    simp only [ones, one_mul, Nat.cast_pow, and_self]
    exact spatial_le _ _ _
  have hc := double_sum_bound hk (g := g) (fun _ ↦ sq_nonneg _) hdiag hoff hd
  have ha := average_bound hk (w := ones) (B := 1) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
    (θ := (r:ℝ)) (r := r) (by rw [sub_self, abs_zero]; positivity) (q^2) hd
  rw [G_energy]
  apply hc.trans
  apply (add_le_add_right (mul_le_mul_of_nonneg_left ha
    (mul_nonneg zero_le_two (divisorLoss_nonneg q hd))) _).trans_eq
  have hs : s.card = q := card_range _
  change (q : ℝ) > 0 at hq
  rw [hs, Nat.cast_pow, show (q:ℝ)^2/(r.den:ℝ) = q by change (q:ℝ)^2/q = q; field_simp]
  unfold q
  ring

theorem A_sum_norm (r : ℚ) {δ E : ℝ} (hd : 0 < δ) (hE : 1 ≤ E)
    (hD : divisorLoss r.den δ ≤ E) (hl : log (r.den : ℝ) ≤ E) :
    ∑ p ∈ box r.den, ‖A r p‖ ≤ 7 * (r.den:ℝ) * √(r.den:ℝ) * E^2 := by
  let q : ℝ := r.den
  have hq : 1 ≤ q := by unfold q; exact_mod_cast (show 1 ≤ r.den from r.pos)
  have hp : 0 < q := by linarith
  have he : 0 < E := by linarith
  have h0 := Real.log_nonneg hq
  have hd0 := divisorLoss_nonneg r.den hd
  have ht : (q+1) * (3*q^2 + q * (1 + log q)) ≤ 10*q^3*E := by
    have h1 : q+1 ≤ 2*q := by linarith
    have h2 : 3*q^2 ≤ 3*q^2*E := le_mul_of_one_le_right (by positivity) hE
    have h3 : q*(1+log q) ≤ q^2*(2*E) :=
      mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
    apply (mul_le_mul h1 (show 3*q^2 + q * (1+log q) ≤ 5*q^2*E by linarith)
      (by positivity) (by positivity)).trans_eq
    ring
  have hs : ∑ p ∈ box r.den, ‖G r.den (numerator r * normForm p)‖^2 ≤ 49*q^3*E^4 := by
    apply (G_energy_le r hd).trans
    have hh : 0 ≤ (q+1) * (3*q^2 + q * (1 + log q)) := by positivity
    calc
      _ ≤ q^3 + 2*E * (q^3 + 2*E * (10*q^3*E)) := by
        change q^3 + 2*divisorLoss r.den δ * (q^3 + 2*divisorLoss r.den δ *
          ((q+1) * (3*q^2 + q * (1 + log q)))) ≤ _
        gcongr
      _ ≤ _ := by
        have hm (n : ℕ) (hn : n ≤ 4) := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hE hn) (by positivity : 0 ≤ q^3)
        linarith [hm 0 (by decide), hm 1 (by decide), hm 3 (by decide),
          show 0 ≤ q^3*E^4 by positivity]
  let f (p : ℕ × ℕ) := ‖G r.den (numerator r * normForm p)‖
  have hcs := sum_mul_sq_le_sq_mul_sq (box r.den) (fun _ ↦ (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hcard : ((box r.den).card:ℝ) = q^2 := by simp [box, q, sq]
  rw [hcard] at hcs
  have hsq : (∑ p ∈ box r.den, f p)^2 ≤ (7*q*√q*E^2*q)^2 := by
    apply hcs.trans
    apply (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp.le]
    ring
  simp only [A, arith, norm_div, Complex.norm_natCast, ← sum_div]
  apply (div_le_iff₀ hp).mpr
  exact le_of_sq_le_sq hsq (by positivity)

end TwoSquares.MajorArc
