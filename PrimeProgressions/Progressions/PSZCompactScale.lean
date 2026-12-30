import Progressions.PSZCompactOrbit

/-!
# The polynomial colouring and finite dilation argument

For each pair P,Q in a coefficient ring R we use a polynomial over the
additive coefficient space (Bool → R[X]). The two coordinates encode the
compact and weak directions. Evaluating first at m, then at p, gives
P(pm),Q(pm). This is the coefficient construction in Bergelson--Leibman
§3.6, with the coefficient slots stored in a polynomial instead of a tuple.
-/

noncomputable section
open Filter Finset Polynomial
open scoped Topology
namespace Progressions.PSZ
namespace Relative

variable {R : Type} [CommRing R]

abbrev Window (R : Type) [CommRing R] := Bool → R[X]

def chart (u : Window R) (b : Bool) : R[X] :=
  u b - C ((u b).eval 0)

@[simp] theorem chart_zero (u : Window R) (b : Bool) :
    (chart u b).eval 0 = 0 := by simp [chart]

def pack (P : Bool → R[X]) : (Window R)[X] :=
  ∑ k ∈ range (univ.sup (fun b => (P b).natDegree) + 1),
    C (fun b => C ((P b).coeff k) * X^k) * X^k

theorem pack_eval (P : Bool → R[X]) (m : ℕ) (s : R) (b : Bool) :
    ((eval (m : Window R) (pack P)) b).eval s = (P b).eval (s * (m:R)) := by
  have hl : (P b).natDegree < univ.sup (fun b => (P b).natDegree)+1 :=
    Nat.lt_succ_of_le (le_sup (f:=fun b => (P b).natDegree) (mem_univ b))
  rw [eval_eq_sum_range' hl]
  simp only [pack,eval_finsetSum,Finset.sum_apply,Pi.mul_apply,
    Pi.pow_apply,Pi.natCast_apply,eval_mul,eval_C,eval_pow,eval_X,eval_natCast,mul_pow,mul_assoc]

theorem pack_zero (P : Bool → R[X]) (hz : ∀ b, (P b).eval 0 = 0) :
    (pack P).eval 0 = 0 := by
  rw [pack,eval_finsetSum,sum_range_succ']
  simp only [eval_C_mul,pow_succ,pow_zero,mul_one]
  funext b
  simp [coeff_zero_eq_eval_zero,hz b]

theorem chart_pack (P : Bool → R[X]) (hz : ∀ b, (P b).eval 0 = 0)
    (u : Window R) (m n : ℕ) (b : Bool) :
    (chart (u + (pack P).eval (m : Window R)) b).eval (n:R) =
      (chart u b).eval (n:R) + (P b).eval ((n*m : ℕ):R) := by
  simp only [chart,eval_sub,eval_C,Pi.add_apply,eval_add,pack_eval,zero_mul,hz,
    add_zero,Nat.cast_mul]
  abel

/-- A polynomial family indexed by positive integer multiples of n. -/
def multiply (p : R[X]) (t : ℕ) := p.comp (X * C (t:R))

theorem eval_multiply (p : R[X]) (t n : ℕ) :
    (multiply p t).eval (n:R) = p.eval ((n*t:ℕ):R) := by
  simp [multiply,eval_comp]

theorem multiply_zero {p : R[X]} (hp : p.eval 0 = 0) (t : ℕ) :
    (multiply p t).eval 0 = 0 := by
  simp [multiply,eval_comp,hp]

def Lower (f : ℕ → ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
    c ≤ (∑ n ∈ Icc 1 N, f n) / N


/-- Positive mean survives a finite choice among bounded dilations.
Keeping the entire sum avoids any measurable selection of witnesses. -/
theorem Lower.dilate {f g : ℕ → ℝ} (hf : Lower f) (hg : ∀ n, 0 ≤ g n)
    {ι : Type} [Fintype ι] (t : ι → ℕ) (ht : ∀ i, 0 < t i)
    (hb : ∀ n, f n ≤ ∑ i, g (n*t i)) : Lower g := by
  obtain ⟨b,hb',K,hK⟩ := hf
  let T := univ.sup t + 1
  have hT : 0 < T := Nat.succ_pos _
  have htu (i : ι) : t i ≤ T := Nat.le_succ_of_le (le_sup (f:=t) (mem_univ i))
  refine ⟨b / (2*T*(Fintype.card ι+1:ℝ)),by positivity,T*(K+1),fun N hN => ?_⟩
  have hM := (Nat.le_div_iff_mul_le hT).mpr (show (K+1)*T ≤ N by rwa [Nat.mul_comm])
  have hN' : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hM' : 0 < N/T := by omega
  have h₁ := (le_div_iff₀ (by positivity : (0:ℝ) < (N/T:ℕ))).mp (hK _ (by omega))
  have h₂ := sum_le_sum (s:=Icc 1 (N/T)) (fun n _ => hb n)
  rw [sum_comm] at h₂
  have h₃ := h₂.trans (sum_le_sum (s:=univ) (fun i _ =>
    dilated_sum (M:=N) (ht i) (htu i) g hg))
  rw [sum_const,card_univ,nsmul_eq_mul] at h₃
  have h₄ : N ≤ 2*T*(N/T) := by
    calc
      N ≤ (N/T+1)*T := ((Nat.div_lt_iff_lt_mul hT).mp (Nat.lt_succ_self _)).le
      _ ≤ (2*(N/T))*T := Nat.mul_le_mul_right T (by omega)
      _ = _ := by ring
  have h₅ : (N:ℝ) ≤ 2*T*((N/T:ℕ):ℝ) := by exact_mod_cast h₄
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hg' : 0 ≤ ∑ n ∈ Icc 1 N, g n := sum_nonneg fun n _ => hg n
  calc
    _ ≤ b*(2*T*((N/T:ℕ):ℝ)) := mul_le_mul_of_nonneg_left h₅ hb'.le
    _ = (2*(T:ℝ))*(b*((N/T:ℕ):ℝ)) := by ring
    _ ≤ (2*(T:ℝ))*((Fintype.card ι:ℝ)*∑ n ∈ Icc 1 N, g n) :=
      mul_le_mul_of_nonneg_left (h₁.trans h₃) (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) hg']

theorem Lower.of_error {f g e : ℕ → ℝ} (hf : Lower f) {a : ℝ} (ha : 0 < a)
    (he : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, e n) / N) atTop (𝓝 0))
    (hb : ∀ n, a * f n ≤ g n + e n) : Lower g := by
  obtain ⟨b,hb',K,hK⟩ := hf
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (he.eventually (gt_mem_nhds (show 0 < a*b/2 by positivity)))
  refine ⟨a*b/2,by positivity,max K T,fun N hN => ?_⟩
  have hl := sum_le_sum (s:=Icc 1 N) (fun n _ => hb n)
  rw [← mul_sum,sum_add_distrib] at hl
  have hh := (mul_le_mul_of_nonneg_left (hK N (le_of_max_le_left hN)) ha.le)
  rw [← mul_div_assoc] at hh
  have hu := hh.trans (div_le_div_of_nonneg_right hl (Nat.cast_nonneg _))
  rw [add_div] at hu
  have ht : (∑ n ∈ Icc 1 N, e n) / N < a*b/2 := hT N (le_of_max_le_right hN)
  linarith

end Relative
end Progressions.PSZ

