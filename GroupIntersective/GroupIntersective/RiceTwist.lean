import GroupIntersective.RicePolynomial
import GroupIntersective.WeylNumbers

/-! # The ordinary Weyl estimate needed on the minor arcs

To impose the residue conditions, expand in additive characters.
This keeps the leading coefficient unchanged and changes only the
linear term. We prove the minor-arc estimate used in Lemma 8.3.
The arbitrarily small power of X there absorbs the P^ρ loss of
classical differencing.
-/
noncomputable section
namespace GroupIntersective.Rice
open Real Polynomial Finset CircleMethod

def wave (f : ℤ[X]) (θ : ℝ) (n : ℤ) := e (θ * ((f.eval n:ℤ):ℝ))

def Twists (f : ℤ[X]) (N θ L : ℝ) :=
  ∀ ξ : ℝ, ‖∑ n ∈ Icc 1 ⌊N⌋, wave f θ n * e (ξ * n)‖ ≤ L

theorem lower {k : ℕ} (hk : 2 ≤ k) {f : ℤ[X]} (hd : f.natDegree = k) (θ ξ : ℝ) :
    LowerTerms k (θ * f.leadingCoeff) (fun n => θ * ((f.eval n:ℤ):ℝ) + ξ * (n:ℝ)) := by
  refine ⟨fun i => θ * (f.coeff i:ℝ) + if i = 1 then ξ else 0, ?_⟩
  funext n
  rw [eval_eq_sum_range,hd,sum_range_succ,leadingCoeff,hd]
  push_cast
  simp_rw [add_mul,ite_mul,zero_mul,sum_add_distrib,mul_assoc]
  rw [sum_ite_eq',if_pos (mem_range.mpr (by omega)),pow_one,← mul_sum]
  ring

theorem twist_eq (f : ℤ[X]) (θ ξ : ℝ) (P : ℤ) :
    (∑ n ∈ Icc 1 P, wave f θ n * e (ξ * n)) =
      phaseExpSum (fun n => θ * ((f.eval n:ℤ):ℝ) + ξ * (n:ℝ)) (Icc 1 P) := by
  rw [phaseExpSum_def]
  exact sum_congr rfl fun n _ => by rw [wave,← e_add,e,stdExp_def,mul_comm]

theorem saving {K k P q : ℕ} (hK : 0 < K) {X C ρ M : ℝ} (hX : 1 ≤ X)
    (hc : 1 ≤ C) (hC : 3*C ≤ X^ρ) (hρ : 0 < ρ)
    (hP : 1 ≤ P) (hX' : (P:ℝ) ≤ X) (ht : X^((2*(K:ℝ)+1)*ρ) ≤ P)
    (hlo : X^((2*(K:ℝ)+1)*ρ) ≤ q)
    (hhi : (q:ℝ) ≤ (P:ℝ)^k / X^((2*(K:ℝ)+1)*ρ))
    (h : M ^ K ≤ C * (P:ℝ)^((K:ℝ)*(1+ρ)) *
      ((q:ℝ)⁻¹ + (P:ℝ)⁻¹ + (q:ℝ)/(P:ℝ)^k)) :
    M ≤ (P:ℝ) / X^ρ := by
  let A := (2*(K:ℝ)+1)*ρ
  have hx : 0 < X := by linarith
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have hA : 0 < X^A := by positivity
  have hw : (q:ℝ)⁻¹ + (P:ℝ)⁻¹ + (q:ℝ)/(P:ℝ)^k ≤ 3 / X^A := by
    have hq : (q:ℝ)/(P:ℝ)^k ≤ 1 / X^A := by
      rw [div_le_div_iff₀ (by positivity) hA,one_mul]
      exact (le_div_iff₀ hA).mp hhi
    rw [← one_div,← one_div (P:ℝ)]
    exact (add_le_add (add_le_add (one_div_le_one_div_of_le hA hlo)
      (one_div_le_one_div_of_le hA ht)) hq).trans_eq (by ring)
  apply le_of_pow_le_pow_left₀ hK.ne' (by positivity)
  apply h.trans
  calc
    _ ≤ C * (P:ℝ)^((K:ℝ)*(1+ρ)) * (3 / X^A) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = (P:ℝ)^K * (3*C * (P:ℝ)^((K:ℝ)*ρ)) / X^A := by
      rw [mul_add,mul_one,Real.rpow_add hp,Real.rpow_natCast]
      ring
    _ ≤ (P:ℝ)^K * (X^ρ * X^((K:ℝ)*ρ)) / X^A := by gcongr
    _ = ((P:ℝ) / X^ρ) ^ K := by
      rw [div_pow,← Real.rpow_mul_natCast hx.le,div_eq_div_iff (by positivity) (by positivity),
        mul_assoc,← Real.rpow_add hx,← Real.rpow_add hx]
      congr 2
      unfold A
      ring

end GroupIntersective.Rice
