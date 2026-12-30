import Progressions.Separator
import Mathlib.Algebra.BigOperators.Fin

/-! Products of bounded tests and the polynomial approximation in (4.15). -/
open Finset Polynomial
noncomputable section
namespace Progressions.Model

variable {d N : ℕ} [NeZero N]


def bias (nu u : Box d N → ℝ) := corr nu (fun _ => 1) u

def Orthogonal (nu : Box d N → ℝ) (F : Set (Box d N → ℝ)) (K : ℕ) (η : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ K → ∀ U : Fin j → Box d N → ℝ, (∀ i, U i ∈ F) →
    |bias nu (fun x => ∏ i, U i x)| ≤ η

variable {ι : Type} [Fintype ι] {F : Set (Box d N → ℝ)}
    {U : ι → Box d N → ℝ} {c : ι → ℝ} {K : ℕ} {η : ℝ} {nu : Box d N → ℝ}

theorem bias_sum {α : Type*} (s : Finset α) (a : α → ℝ) (V : α → Box d N → ℝ) :
    bias nu (fun x => ∑ i ∈ s, a i * V i x) = ∑ i ∈ s, a i * bias nu (V i) := by
  unfold bias corr
  simp only [mul_sum]
  rw [mass_sum (f:=fun i x => (nu x - 1) * (a i * V i x))]
  refine sum_congr rfl fun i _ => ?_
  rw [← mass_smul]
  congr 1
  ext x
  ring

theorem sum_bound {α : Type*} (s : Finset α) (a v : α → ℝ)
    (hv : ∀ i ∈ s, |v i| ≤ η) :
    |∑ i ∈ s, a i * v i| ≤ (∑ i ∈ s, |a i|) * η := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [sum_mul]
  exact sum_le_sum (fun i hi => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv i hi) (abs_nonneg _))

omit [NeZero N] in
theorem combination_bound (hF : ∀ u ∈ F, ∀ x, |u x| ≤ 1) (hu : ∀ i, U i ∈ F)
    (hc : ∑ i, |c i| = 1) (x : Box d N) : |∑ i, c i * U i x| ≤ 1 :=
  (sum_bound univ c (fun i => U i x) (fun i _ => hF _ (hu i) x)).trans_eq (by rw [hc,one_mul])

theorem mixed_moment (ho : Orthogonal nu F K η) (hu : ∀ i, U i ∈ F)
    (hc : ∑ i, |c i| = 1) (n j : ℕ) (hn : n+j ≤ K)
    (V : Fin j → Box d N → ℝ) (hv : ∀ i, V i ∈ F) :
    |bias nu (fun x => (∑ i, c i * U i x)^n * ∏ i, V i x)| ≤ η := by
  induction n generalizing j with
  | zero => simpa using ho j (by omega) V hv
  | succ n ih =>
    let φ := fun x => ∑ i, c i * U i x
    let A := fun i => fun x => φ x ^ n * (U i x * ∏ l, V l x)
    have he : (fun x => (∑ i, c i * U i x)^(n+1) * ∏ l, V l x) =
        fun x => ∑ i, c i * A i x := by
      ext x
      rw [pow_succ,mul_sum,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      unfold A φ
      ring
    have hh (i : ι) : |bias nu (A i)| ≤ η := by
      let Y : Fin (j+1) → Box d N → ℝ := Fin.cons (U i) V
      have hY : ∀ l, Y l ∈ F := by
        intro l
        cases l using Fin.cases with
        | zero => simpa [Y] using hu i
        | succ l => simpa [Y] using hv l
      simpa only [Fin.prod_univ_succ,Y,Fin.cons_zero,Fin.cons_succ,A,φ] using
        ih (j+1) (by omega) Y hY
    rw [he,bias_sum]
    exact (sum_bound _ c _ (fun i _ => hh i)).trans_eq (by rw [hc,one_mul])

theorem moment (ho : Orthogonal nu F K η) (hu : ∀ i, U i ∈ F)
    (hc : ∑ i, |c i| = 1) (j : ℕ) (hj : j ≤ K) :
    |bias nu (fun x => (∑ i, c i * U i x)^j)| ≤ η := by
  simpa using mixed_moment ho hu hc j 0 hj (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

def cost (p : Polynomial ℝ) := ∑ j ∈ range (p.natDegree + 1), |p.coeff j|

theorem polynomial_bias (p : Polynomial ℝ) (ho : Orthogonal nu F p.natDegree η)
    (hu : ∀ i, U i ∈ F) (hc : ∑ i, |c i| = 1) :
    |bias nu (fun x => p.eval (∑ i, c i * U i x))| ≤ cost p * η := by
  have he (y : ℝ) : p.eval y = ∑ j ∈ range (p.natDegree + 1), p.coeff j * y ^ j := by
    conv => lhs; rw [p.as_sum_range' (p.natDegree + 1) (Nat.lt_succ_self _)]
    simp [eval_finsetSum]
  simp_rw [he]
  rw [bias_sum (V:=fun j x => (∑ i, c i * U i x)^j)]
  exact sum_bound _ _ _ (fun j hj => moment ho hu hc j (Nat.le_of_lt_succ (mem_range.mp hj)))

end Progressions.Model
