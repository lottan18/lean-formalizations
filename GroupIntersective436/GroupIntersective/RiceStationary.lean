import GroupIntersective.RicePartition
import GroupIntersective.RiceTaylor
import GroupIntersective.ResidueFourier

/-! # Stationary classes for the complete sum

Translate by multiples of p^(n-t-1) in the original variable. Once
n ≥ t + v_p(k!) + 2, the terms on a class vanish unless that class
is a root of the normalized derivative modulo p. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace GroupIntersective.Rice
variable {p q m n t k j : ℕ} {a : ℤ} {f g : ℤ[X]}

theorem total_blocks_zero [NeZero q] [NeZero m] {F : ℤ → ℂ} (hf : period q F)
    (d : ℤ) (hz : ∀ x : ℤ, ∑ i ∈ range m, F (x + d*i) = 0) :
    total q F = 0 := by
  apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne m : (m:ℂ) ≠ 0)
  calc
    _ = ∑ i ∈ range m, total q (fun x => F (x+d*i)) := by
      simp only [total_translate hf,sum_const,card_range,nsmul_eq_mul]
    _ = 0 := by
      unfold total
      rw [sum_comm]
      exact sum_eq_zero fun _ _ => hz _
    _ = _ := (mul_zero _).symm

theorem linear_blocks_zero [NeZero q] [NeZero m] (ha : IsCoprime a (q:ℤ))
    {D : ℕ} (he : q = D*m) (x d b : ℤ) (hb : ¬ (m:ℤ) ∣ b)
    (hl : ∀ i : ℤ, f.eval (x + d*i) ≡ f.eval x + b*(D:ℤ)*i [ZMOD (q:ℤ)]) :
    ∑ i ∈ range m, phase f q a (x+d*i) = 0 := by
  have hq := NeZero.pos q
  have hm := NeZero.pos m
  have hD : 0 < D := by rw [he] at hq; exact Nat.pos_of_mul_pos_right hq
  have hma := ha.of_isCoprime_of_dvd_right
    (Int.natCast_dvd_natCast.mpr (show m ∣ q by rw [he]; exact dvd_mul_left _ _))
  have hne : ¬ ((a*b:ℤ):ZMod m) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => hb (hma.symm.dvd_of_dvd_mul_left h)
  have ht (i : ℕ) : phase f q a (x+d*i) =
      phase f q a x * e ((i:ℝ)*(((a*b:ℤ):ℝ)/m)) := by
    rw [phase,phase,character_congr hq ((hl i).mul_left a),character,character,← e_add]
    congr 1
    rw [he]
    push_cast
    field_simp
  rw [sum_congr rfl (fun i _ => ht i),← mul_sum,character_sum,if_neg hne,mul_zero]

theorem nonstationary (hp : p.Prime) [NeZero p] (hf : f.natDegree ≤ k)
    (hd : derivative f = C ((p:ℤ)^t) * g) (he : t + factOrd p k + 2 ≤ n)
    (ha : IsCoprime a ((p^n:ℕ):ℤ)) (x : ℤ) (hx : ¬ (p:ℤ) ∣ g.eval x) :
    full (branch f p x) (p^n) a = 0 := by
  let j := n - t - 1
  have hj : 1 ≤ j := by unfold j; omega
  have hj' : n ≤ (t - factOrd p k) + j*2 := by unfold j; omega
  apply total_blocks_zero (m:=p) (phase_period _ _ _) ((p:ℤ)^(j-1))
  intro y
  let z := x + (p:ℤ)*y
  have hz : ¬ (p:ℤ) ∣ g.eval z := by
    have hc : z ≡ x [ZMOD (p:ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp [z]
    exact mt (dvd_eval_congr g (dvd_refl p) hc).mp hx
  have hu : p^n = p^(j+t)*p := by rw [← pow_succ]; congr 1; unfold j; omega
  have hw : ∑ i ∈ range p, phase f (p^n) a (z+(p:ℤ)^j*i) = 0 := by
    apply linear_blocks_zero ha hu z _ (g.eval z) hz
    intro i
    have ht := linearize_power hp hf hd z i hj'
    rw [hd,eval_mul,eval_C] at ht
    rw [Nat.cast_pow p (j+t),pow_add]
    convert ht using 1
    ring
  convert hw using 1
  apply sum_congr rfl
  intro i _
  rw [phase,phase,branch_eval,mul_add,← mul_assoc,← pow_succ',
    Nat.sub_add_cancel hj,← add_assoc]

end GroupIntersective.Rice
