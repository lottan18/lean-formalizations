import Progressions.Detect
/-! A bound on signed linear combinations of products is stable under
multiplication. The number of fixed tests may depend on the accuracy. -/
open Finset
noncomputable section
namespace Progressions.Repair
open Model
variable {d N : ℕ} [NeZero N]
local notation "G" => Box d N

open Polynomial

def small (W : G → ℝ) (F : Set (G → ℝ)) (K : ℕ) (b : ℝ) :=
  ∀ j : ℕ, j ≤ K → ∀ U : Fin j → G → ℝ, (∀ i, U i ∈ F) →
    |pair W (fun x => ∏ i, U i x)| ≤ b

def controlled (F : Set (G → ℝ)) (K : ℕ) (C : ℝ) (P : G → ℝ) : Prop :=
  ∀ W b, 0 ≤ b → small W F K b → |pair W P| ≤ C*b

variable {F : Set (Box d N → ℝ)} {P Q W : Box d N → ℝ} {K J : ℕ} {C E b : ℝ}

theorem one_controlled : controlled F 0 1 (fun _ => 1) := by
  intro W b _ h
  simpa using h 0 le_rfl (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

theorem mul_small (h : small W F (K+J) b) (hc : controlled F K C P) (hb : 0 ≤ b) :
    small (fun x => W x * P x) F J (C*b) := by
  intro j hj U hu
  let V (x) := ∏ i, U i x
  have he (f : G → ℝ) : pair (fun x => W x * f x) V =
      pair (fun x => W x * V x) f := by
    unfold pair
    simp_rw [mul_right_comm (W _) (f _) (V _)]
  rw [show pair (fun x => W x * P x) (fun x => ∏ i, U i x) = _ from he P]
  apply hc _ _ hb
  intro k hk T ht
  let A : Fin (k+j) → G → ℝ := Fin.append T U
  have ha : ∀ i, A i ∈ F := by
    intro i
    cases i using Fin.addCases with
    | left i => simpa [A] using ht i
    | right i => simpa [A] using hu i
  have hh := h (k+j) (by omega) A ha
  simp only [Fin.prod_univ_add, A, Fin.append_left, Fin.append_right] at hh
  rw [← he]
  simpa only [pair,V,mul_assoc] using hh

theorem controlled.mul (hp : controlled F K C P) (hq : controlled F J E Q)
    (hc : 0 ≤ C) : controlled F (K+J) (C*E) (fun x => P x * Q x) := by
  intro W b hb h
  have hh := hq _ _ (mul_nonneg hc hb) (mul_small h hp hb)
  rw [mul_left_comm E,← mul_assoc] at hh
  simpa only [pair,mul_assoc] using hh

theorem polynomial_controlled {ι : Type} [Fintype ι] {U : ι → G → ℝ}
    {c : ι → ℝ} (hu : ∀ i, U i ∈ F) (hc : ∑ i, |c i| = 1)
    (p : Polynomial ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    controlled F p.natDegree (cost p) (fun x => p.eval (s * ∑ i, c i * U i x)) := by
  intro W b hb hw
  have ho : Orthogonal (fun x => W x + 1) F p.natDegree b := by
    intro j hj Y hy
    simpa only [bias,corr,add_sub_cancel_right,pair] using hw j hj Y hy
  let T := fun x => ∑ i, c i * U i x
  have hpow (j) (hj : j ≤ p.natDegree) :
      |pair W (fun x => (s*T x)^j)| ≤ b := by
    have hm : |pair W (fun x => (T x)^j)| ≤ b := by
      simpa only [pair,T,bias,corr,add_sub_cancel_right] using moment ho hu hc j hj
    unfold pair at *
    simp_rw [mul_pow, mul_left_comm (W _) (s^j) _, mass_smul, abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hs)).trans hm
  have he (y : ℝ) : p.eval y = ∑ j ∈ range (p.natDegree + 1), p.coeff j * y ^ j := by
    conv => lhs; rw [p.as_sum_range' (p.natDegree + 1) (Nat.lt_succ_self _)]
    simp [eval_finsetSum]
  change |pair W (fun x => p.eval (s*T x))| ≤ _
  simp_rw [he]
  unfold pair
  simp only [mul_sum,mul_left_comm (W _) (p.coeff _) _]
  rw [mass_sum (f:=fun j x => p.coeff j * (W x * (s*T x)^j))]
  simp_rw [mass_smul]
  exact sum_bound _ _ _ fun j hj => hpow j (Nat.le_of_lt_succ (mem_range.mp hj))

theorem controlled_prod {k : ℕ} (Z : Fin k → G → ℝ) (h : ∀ i, controlled F K C (Z i))
    (hc : 0 ≤ C) : controlled F (k*K) (C^k) (fun x => ∏ i, Z i x) := by
  induction k with
  | zero => simpa using (one_controlled (F:=F))
  | succ k ih =>
    simp only [Fin.prod_univ_succ,Nat.succ_mul,Nat.add_comm (k*K),pow_succ']
    exact (h 0).mul (ih (fun i => Z i.succ) (fun i => h i.succ)) hc

end Progressions.Repair
