import FunctionFieldBourgain.Approximation

/-! # The Weyl estimates in Laurent coordinates

These statements use arbitrary Laurent series, the unnormalized
exponential sum, and explicit polynomial numerators and denominators.
The parameter η may vanish.
-/
noncomputable section
namespace FunctionFieldBourgain.AtInfinity
open Polynomial Finset Function
open scoped ENNReal
variable {F : Type*} [Field F] [Fintype F] {ι : Type} [Fintype ι] {r : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [CharP F p]

/-- The unnormalized exponential sum. -/
def exponentialSum (r : ι → ℕ) (n : ℕ) (x : ι → LaurentSeries F) : ℂ :=
  ∑ f ∈ ball F n, traceCharacter F ((∑ i, x i * (embed f)^(r i)).coeff 1)

theorem rescale (r : ι → ℕ) (n : ℕ) (x : ι → LaurentSeries F) :
    (Fintype.card F:ℝ≥0∞)^n * ‖weyl r n (residue ∘ x)‖ₑ = ‖exponentialSum r n x‖ₑ := by
  have hc : (Fintype.card F:ℂ)^n * weyl r n (residue ∘ x) = exponentialSum r n x := by
    rw [weyl,← mul_assoc,inv_pow,mul_inv_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),one_mul,exponentialSum]
    apply sum_congr rfl
    intro f _
    unfold phase dotResidue
    rw [HahnSeries.coeff_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    change (embed (f^(r i)) * x i).coeff 1 = _
    rw [map_pow,mul_comm]
  have he : ‖(Fintype.card F:ℂ)^n‖ₑ = (Fintype.card F:ℝ≥0∞)^n := by
    rw [← ofReal_norm,norm_pow,Complex.norm_natCast,ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast]
  rw [← hc,enorm_mul,he]

theorem power_shift (F : Type*) [Field F] [Fintype F] (n : ℕ) (η : ℝ) :
    (Fintype.card F:ℝ≥0∞)^((n:ℝ)-η) = (Fintype.card F:ℝ≥0∞)^n * threshold F η := by
  rw [sub_eq_add_neg,ENNReal.rpow_add _ _ (by positivity) (by finiteness),ENNReal.rpow_natCast]
  rfl

theorem lower {n : ℕ} {η : ℝ} {x : ι → LaurentSeries F}
    (h : (Fintype.card F:ℝ≥0∞)^((n:ℝ)-η) ≤ ‖exponentialSum r n x‖ₑ) :
    threshold F η ≤ ‖weyl r n (residue ∘ x)‖ₑ := by
  rw [power_shift,← rescale] at h
  exact (ENNReal.mul_le_mul_iff_right (by positivity) (by finiteness)).mp h

/-- A coprime pair with the specified accuracy. -/
def Pair (k n : ℕ) (L : ℝ) (x : LaurentSeries F) :=
  ∃ a g : F[X], g.Monic ∧ IsCoprime a g ∧
    OrdLT (embed g * x - embed a) (-(k:ℝ)*n + L) ∧ (g.natDegree:ℝ) ≤ L

/-- arXiv Theorem 6. The constants precede the choice of ε. -/
theorem theorem_6 (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (hi : Injective r) (hr : ∀ i, 0 < r i) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ (x : ι → LaurentSeries F) (η : ℝ), 0 ≤ η → η ≤ c*n →
      (Fintype.card F:ℝ≥0∞)^((n:ℝ)-η) ≤ ‖exponentialSum r n x‖ₑ →
      ∀ i, StarMax p r i → Pair (r i) n (ε*n+C*η) (x i) := by
  obtain ⟨c,C,hc,hC,h⟩ := Arxiv.theorem_6 F p _ r hi hr
  refine ⟨c,C,hc,hC,fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun n hn x η hη hu he i hs => ?_⟩
  obtain ⟨g,hg,hd,ha⟩ := hN n hn _ η hη hu (lower he) i hs
  exact ⟨_,g,hg.1,reduced_coprime hg,ord_accuracy ha,hd⟩

/-- arXiv Theorem 7. The numerator and denominator may be chosen coprime. -/
theorem theorem_7 (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (hi : Injective r) (hr : ∀ i, 0 < r i) :
    ∃ c C D : ℝ, 0 < c ∧ 0 < C ∧ 0 < D ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ (x : ι → LaurentSeries F) (η : ℝ), 0 ≤ η → η ≤ c*n →
      (Fintype.card F:ℝ≥0∞)^((n:ℝ)-η) ≤ ‖exponentialSum r n x‖ₑ →
      ∀ i, StarMax p r i → Pair (r i) n (C*η+D) (x i) := by
  obtain ⟨c,C,D,hc,hC,hD,N,hN⟩ := Arxiv.theorem_7 F p _ r hi hr
  exact ⟨c,C,D,hc,hC,hD,N,fun n hn x η hη hu he i hs =>
    approx_pair (hN n hn _ η hη hu (lower he) i hs)⟩

/-- arXiv Corollary C.1. -/
theorem corollary_C_1 (F : Type*) [Field F] [Fintype F] [CharP F p]
    (hi : Injective r) (hr : ∀ i, 0 < r i) (hp : ∀ i, p.Coprime (r i)) :
    ∃ c C D : ℝ, 0 < c ∧ 0 < C ∧ 0 < D ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ (x : ι → LaurentSeries F) (η : ℝ), 0 ≤ η → η ≤ c*n →
      (Fintype.card F:ℝ≥0∞)^((n:ℝ)-η) ≤ ‖exponentialSum r n x‖ₑ →
      ∀ i, Pair (r i) n (C*η+D) (x i) := by
  obtain ⟨c,C,D,hc,hC,hD,N,hN⟩ := Arxiv.corollary_C_1 F p _ r hi hr hp
  exact ⟨c,C,D,hc,hC,hD,N,fun n hn x η hη hu he i =>
    approx_pair (hN n hn _ η hη hu (lower he) i)⟩

end FunctionFieldBourgain.AtInfinity
