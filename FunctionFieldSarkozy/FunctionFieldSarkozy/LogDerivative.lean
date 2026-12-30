import FunctionFieldSarkozy.HayesEstimate
import Mathlib.Algebra.Polynomial.Derivative

/-! The logarithmic derivative of the finite Euler product modulo X^(n+1).
All identities are polynomial identities, so there is no convergence input. -/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset
open scoped Classical
noncomputable section

variable {n k : ℕ} {P Q S T : ℂ[X]}

def Matches (n : ℕ) (P S : ℂ[X]) : Prop := X^(n+1) ∣ X*derivative P + P*S

theorem Matches.mul (hp : Matches n P S) (hq : Matches n Q T) :
    Matches n (P*Q) (S+T) := by
  unfold Matches
  rw [derivative_mul,show X*(derivative P*Q + P*derivative Q)+(P*Q)*(S+T) =
    (X*derivative P+P*S)*Q + (X*derivative Q+Q*T)*P by ring]
  exact dvd_add (dvd_mul_of_dvd_left hp Q) (dvd_mul_of_dvd_left hq P)

theorem Matches.prod {I : Type*} (s : Finset I) (p f : I → ℂ[X])
    (h : ∀ i ∈ s, Matches n (p i) (f i)) :
    Matches n (∏ i ∈ s, p i) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Matches]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Matches.coeff_zero (hp : Matches n P S) (he : X^(n+1) ∣ P-1) : S.coeff n = 0 := by
  have hd : X^(n+1) ∣ X*derivative P := by
    obtain ⟨Q,hQ⟩ := he
    rw [sub_eq_iff_eq_add.mp hQ,map_add,derivative_one,add_zero,derivative_mul,derivative_X_pow,
      Nat.add_sub_cancel]
    exact ⟨C ((n+1:ℕ):ℂ)*Q + X*derivative Q,by ring⟩
  have hh : X^(n+1) ∣ S := by
    have ht := dvd_sub (dvd_sub hp hd) (dvd_mul_of_dvd_left he S)
    exact (show X^(n+1) ∣ (X*derivative P + P*S - X*derivative P) - (P-1)*S from ht)
      |> fun hh => by convert hh using 1; ring
  exact X_pow_dvd_iff.mp hh n (by omega)

def factor (k : ℕ) (a : ℂ) := (1:ℂ[X]) - C a * X^k

def contributions (n k : ℕ) (a : ℂ) :=
  ∑ m ∈ range n, C (k:ℂ) * (C a * X^k)^(m+1)

theorem match_factor (n : ℕ) (hk : 0 < k) (a : ℂ) :
    Matches n (factor k a) (contributions n k a) := by
  let Y : ℂ[X] := C a*X^k
  have h : X*derivative (factor k a) = -C (k:ℂ)*Y := by
    rw [factor,map_sub,derivative_one,derivative_C_mul,derivative_X_pow]
    have he : (X:ℂ[X])*X^(k-1) = X^k := by rw [← pow_succ',Nat.sub_add_cancel hk]
    unfold Y
    linear_combination -C a * C (k:ℂ) * he
  have ht : contributions n k a = C (k:ℂ) * Y * ∑ m ∈ range n, Y^m := by
    rw [contributions,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ',← mul_assoc]
  have hh : (X:ℂ[X]) ∣ Y := dvd_mul_of_dvd_right (dvd_pow_self X hk.ne') _
  unfold Matches
  rw [h,ht]
  change _ ∣ -C (k:ℂ)*Y + (1-Y)*(C (k:ℂ)*Y * ∑ m ∈ range n, Y^m)
  rw [show -C (k:ℂ)*Y + (1-Y)*(C (k:ℂ)*Y * ∑ m ∈ range n, Y^m) =
    -C (k:ℂ)*Y^(n+1) by
      rw [pow_succ]
      linear_combination -C (k:ℂ)*Y * mul_geom_sum Y n]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hh _) _

theorem contributions_coeff (hn : 0 < n) (hk : 0 < k) (a : ℂ) :
    (contributions n k a).coeff n = if k ∣ n then (k:ℂ)*a^(n/k) else 0 := by
  have he (m : ℕ) :
      (C (k:ℂ) * (C a * X^k)^(m+1)).coeff n =
        if n = k*(m+1) then (k:ℂ)*a^(m+1) else 0 := by
    rw [mul_pow,← pow_mul,← C_pow,← mul_assoc,← map_mul,coeff_C_mul_X_pow]
  rw [contributions,finsetSum_coeff]
  simp only [he]
  split
  next hd =>
    have h1 : 0 < n/k := Nat.div_pos (Nat.le_of_dvd hn hd) hk
    have h2 : n/k ≤ n := Nat.div_le_self _ _
    rw [sum_eq_single_of_mem (n/k-1) (mem_range.mpr (by omega)),Nat.sub_add_cancel h1,
      Nat.mul_div_cancel' hd,if_pos rfl]
    intro j _ hj
    exact if_neg (fun hh => hj (by rw [hh,Nat.mul_div_cancel_left _ hk,Nat.add_sub_cancel]))
  next hd =>
    exact sum_eq_zero fun m _ => if_neg (fun he => hd ⟨_,he⟩)

end
end FunctionFieldSarkozy.Paper.Hayes
