import OddPowers.VMVTHolderBasic
import OddPowers.VMVTScale
import OddPowers.VMVTMoves

/-! Mixed moments as weighted products. Keeping the integer powers
throughout accommodates signals and masses which vanish. -/
noncomputable section
open Finset
namespace OddPowers.VMVT
namespace Holder

variable {Ω : Type} [Fintype Ω]

variable {m n k s t u v a b : ℕ}
  {w x y : Ω → ℝ} {X Y E L M N : ℝ}

def integral (w x y : Ω → ℝ) (s t : ℕ) :=
  ∑ i, w i * (x i ^ (2*s) * y i ^ (2*t))

lemma nonneg (hw : ∀ i, 0≤w i) (hx : ∀ i, 0≤x i) (hy : ∀ i, 0≤y i) (s t : ℕ) :
    0 ≤ integral w x y s t := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (hw _) (mul_nonneg (pow_nonneg (hx _) _) (pow_nonneg (hy _) _))

lemma monomial (hk : k=m+n) (hs : s*k=u*m+a*n) (ht : t*k=v*m+b*n) (w x y : ℝ) :
    (w * (x^s*y^t))^k = (w * (x^u*y^v))^m * (w * (x^a*y^b))^n := by
  simp only [mul_pow,←pow_mul]
  rw [hs,ht,hk,pow_add,pow_add,pow_add]
  ring

lemma combine (hk : k=m+n) (hk' : 0<k) (hs : s*k=u*m+a*n) (ht : t*k=v*m+b*n)
    (hw : ∀ i, 0≤w i) (hx : ∀ i, 0≤x i) (hy : ∀ i, 0≤y i)
    (hX : 0≤X) (hY : 0≤Y) (he : 0≤E) (hL : 0≤L) (hM : 0≤M) (hN : 0≤N)
    (hLM : L^m*M^n≤N^k)
    (ha : integral w x y u v ≤ L*E*X^u*Y^v)
    (hb : integral w x y a b ≤ M*E*X^a*Y^b) :
    integral w x y s t ≤ N*E*X^s*Y^t := by
  apply le_of_pow_le_pow_left₀ hk'.ne' (by positivity)
  calc
    _ ≤ integral w x y u v ^ m * integral w x y a b ^ n := by
      unfold integral
      apply sum_pow hk hk'
      · exact fun i => mul_nonneg (hw _) (mul_nonneg (pow_nonneg (hx _) _) (pow_nonneg (hy _) _))
      · exact fun i => mul_nonneg (hw _) (mul_nonneg (pow_nonneg (hx _) _) (pow_nonneg (hy _) _))
      · exact fun i => mul_nonneg (hw _) (mul_nonneg (pow_nonneg (hx _) _) (pow_nonneg (hy _) _))
      intro i
      apply monomial hk
      · rw [mul_assoc,hs,mul_add,mul_assoc,mul_assoc]
      · rw [mul_assoc,ht,mul_add,mul_assoc,mul_assoc]
    _ ≤ (L*E*X^u*Y^v)^m * (M*E*X^a*Y^b)^n :=
      mul_le_mul (pow_le_pow_left₀ (nonneg hw hx hy _ _) ha _)
        (pow_le_pow_left₀ (nonneg hw hx hy _ _) hb _)
        (pow_nonneg (nonneg hw hx hy _ _) _) (by positivity)
    _ = (L^m*M^n)*(E*(X^s*Y^t))^k := by
      rw [monomial hk hs ht]
      simp only [mul_pow]
      ring
    _ ≤ N^k*(E*(X^s*Y^t))^k := mul_le_mul_of_nonneg_right hLM (by positivity)
    _ = (N*E*X^s*Y^t)^k := by rw [←mul_pow]; ring

lemma energy_as (d : ℕ) (w : Ω → ℝ) (f : ℕ → Ω → ℂ) (A B : Finset ℕ) :
    energy d w f A =
    integral w (fun i => ‖signal f A i‖) (fun i => ‖signal f B i‖) (tri d) 0 := by
  simp [integral,energy,twice_tri]

lemma integral_swap (w x y : Ω → ℝ) (s t : ℕ) :
    integral w x y s t = integral w y x t s := by
  apply sum_congr rfl
  intro i _
  rw [mul_comm (x i ^ (2*s))]

lemma mix_as {d l : ℕ} (_hl : l≤d) (w : Ω → ℝ) (f : ℕ → Ω → ℂ) (A B : Finset ℕ) :
    mix d l w f A B =
    integral w (fun i => ‖signal f A i‖) (fun i => ‖signal f B i‖) (tri l) (tri d-tri l) := by
  simp [integral,mix,Nat.mul_sub_left_distrib,twice_tri]

lemma mass_nonnegative {μ : ℕ → ℝ} (hμ : ∀ i, 0≤μ i) (A : Finset ℕ) :
    0 ≤ mass μ A := sum_nonneg (fun i _ => hμ i)


lemma balance {d l : ℕ} (hl : 1≤l) (hld : l<d) :
    tri l * (d-l+1) = (tri d - tri (d-l))*1 + tri (l-1)*(d-l) ∧
    (tri d - tri l)*(d-l+1) = tri (d-l)*1 + (tri d-tri (l-1))*(d-l) := by
  generalize ht : d-l=t
  have he : power l * (t+1) + power t = power d + power (l-1)*t := by
    rw [show d=t+l by omega]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l≠0 by omega)
    simp only [power,Nat.succ_sub_one,Nat.succ_eq_add_one]
    ring
  simp only [←twice_tri] at he
  have hs₁ := Nat.sub_add_cancel (tri_mono (show t≤d by omega))
  have hs₂ := Nat.sub_add_cancel (tri_mono hld.le)
  have hs₃ := Nat.sub_add_cancel (tri_mono (show l-1≤d by omega))
  constructor
  · linarith
  · have h₂ := congrArg (fun x => x*(t+1)) hs₂
    have h₃ := congrArg (fun x => x*t) hs₃
    linarith

end Holder
end OddPowers.VMVT
end
