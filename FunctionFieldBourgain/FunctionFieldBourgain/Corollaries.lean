import FunctionFieldBourgain.Weyl

/-! # The oscillatory estimates and complete sums in Laurent coordinates -/
noncomputable section
namespace FunctionFieldBourgain.AtInfinity
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F : Type*} [Field F] {g b : F[X]}

theorem embed_leading {f : F[X]} (hf : f ≠ 0) :
    (embed f).leadingCoeff = f.leadingCoeff := by
  rw [HahnSeries.leadingCoeff_eq,embed_order hf,embed_at,coeff_natDegree]

theorem residue_small_fraction (hg : g.Monic) (hb : b.degree < g.degree) :
    (embed b / embed g).coeff 1 = b.coeff (g.natDegree-1) := by
  by_cases hz : b = 0
  · simp [hz]
  rw [degree_eq_natDegree hz,degree_eq_natDegree hg.ne_zero] at hb
  have ht : b.natDegree < g.natDegree := WithBot.coe_lt_coe.mp hb
  let x := embed b / embed g
  have hx : x ≠ 0 := div_ne_zero (embed_ne hz) (embed_ne hg.ne_zero)
  have he : x * embed g = embed b := div_mul_cancel₀ _ (embed_ne hg.ne_zero)
  have ho := congrArg HahnSeries.order he
  rw [HahnSeries.order_mul hx (embed_ne hg.ne_zero),embed_order hg.ne_zero,
    embed_order hz] at ho
  change x.coeff 1 = _
  by_cases hd : b.natDegree = g.natDegree-1
  · have hl := congrArg HahnSeries.leadingCoeff he
    rw [HahnSeries.leadingCoeff_mul,embed_leading hg.ne_zero,embed_leading hz,
      hg.leadingCoeff,mul_one,HahnSeries.leadingCoeff_eq,show x.order = 1 by omega] at hl
    rw [← hd,coeff_natDegree]
    exact hl
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega)]

theorem residue_fraction (hg : g.Monic) (a : F[X]) :
    residue (embed a / embed g) = frac a g := by
  apply LinearMap.ext
  intro f
  have he : embed f * (embed a / embed g) =
      embed ((f*a) %ₘ g) / embed g + embed ((f*a) /ₘ g) := by
    rw [← mul_div_assoc,← map_mul]
    conv_lhs => rw [← modByMonic_add_div (f*a) g]
    rw [map_add,map_mul,add_div,mul_div_cancel_left₀ _ (embed_ne hg.ne_zero)]
  change (embed f * (embed a / embed g)).coeff 1 = _
  rw [he,HahnSeries.coeff_add,embed_residue,add_zero]
  exact residue_small_fraction hg (degree_modByMonic_lt _ hg)

variable [Fintype F] {ι : Type} [Fintype ι] {r : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Shifted order d = rn + ord β, including negative integral values. -/
theorem shifted {x : LaurentSeries F} (hx : 0 < x.order) (m : ℕ) :
    Arxiv.ShiftedOrder m (m-x.order) (residue x) := by
  let j := (x.order-1).toNat
  have hj : (j:ℤ)+1 = x.order := by unfold j; omega
  refine ⟨j,by omega,LLWProof.close_monomials (fun i => ?_),?_⟩
  · rw [residue_pow]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  · intro h
    have hz := h (X^j) (mem_ball.mpr (by rw [degree_X_pow]; exact_mod_cast Nat.lt_succ_self _))
    rw [residue_pow,hj] at hz
    exact hx.ne' ((HahnSeries.coeff_order_eq_zero.mp hz) ▸ HahnSeries.order_zero)

theorem upper {A : ℝ≥0∞} {η : ℝ} {n : ℕ} {x : ι → LaurentSeries F}
    (h : ‖weyl r n (residue ∘ x)‖ₑ ≤ A * threshold F η) :
    ‖exponentialSum r n x‖ₑ ≤ A * (Fintype.card F:ℝ≥0∞)^((n:ℝ)-η) := by
  rw [← rescale,power_shift,mul_left_comm A]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Proposition B.1 for a finite order at the selected coordinate. -/
theorem proposition_B_1 (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (hi : Injective r) (hr : ∀ i, 0 < r i) :
    ∃ (A : ℝ≥0∞) (c : ℝ), A ≠ ∞ ∧ 0 < c ∧
      ∀ (n : ℕ) (x : ι → LaurentSeries F) (i : ι), StarMax p r i → 0 < (x i).order →
        let d : ℤ := (r i*n:ℕ) - (x i).order
        d < n → ‖exponentialSum r n x‖ₑ ≤ A * (Fintype.card F:ℝ≥0∞)^((n:ℝ)-c*d) := by
  obtain ⟨A,c,hA,hc,h⟩ := Arxiv.proposition_B_1 F p hi hr
  exact ⟨A,c,hA,hc,fun n x i hs hx hd => upper (h n _ i hs _ (shifted hx _) hd)⟩

/-- Corollary C.2 for a finite order at the selected coordinate. -/
theorem corollary_C_2 (F : Type*) [Field F] [Fintype F] [CharP F p]
    (hi : Injective r) (hr : ∀ i, 0 < r i) (hp : ∀ i, p.Coprime (r i)) :
    ∃ (A : ℝ≥0∞) (c : ℝ), A ≠ ∞ ∧ 0 < c ∧
      ∀ (n : ℕ) (x : ι → LaurentSeries F) (i : ι), 0 < (x i).order →
        let d : ℤ := (r i*n:ℕ) - (x i).order
        2*d < n → ‖exponentialSum r n x‖ₑ ≤ A * (Fintype.card F:ℝ≥0∞)^((n:ℝ)-c*d) := by
  obtain ⟨A,c,hA,hc,h⟩ := Arxiv.corollary_C_2 F hi hr hp
  exact ⟨A,c,hA,hc,fun n x i hx hd => upper (h n _ i _ (shifted hx _) hd)⟩

/-- Includes the order −∞ case of both estimates. -/
theorem trivial_estimate (r : ι → ℕ) (n : ℕ) (x : ι → LaurentSeries F) :
    ‖exponentialSum r n x‖ₑ ≤ (Fintype.card F:ℝ≥0∞)^n := by
  rw [← rescale]
  exact mul_le_of_le_one_right (by positivity) (weyl_le_one _ _ _)

/-- Corollary C.3 for rational Laurent frequencies aᵢ/h. -/
theorem corollary_C_3 (F : Type*) [Field F] [Fintype F] [CharP F p]
    (hi : Injective r) (hr : ∀ i, 0 < r i) (hp : ∀ i, p.Coprime (r i)) :
    ∃ (B : ℝ≥0∞) (γ : ℝ), B ≠ ∞ ∧ 0 < γ ∧
      ∀ h : F[X], h.Monic → ∀ a : ι → F[X], IsCoprime h (univ.gcd a) →
        ‖exponentialSum r h.natDegree (fun i => embed (a i) / embed h)‖ₑ ≤
          B * (Fintype.card F:ℝ≥0∞)^((h.natDegree:ℝ)-γ*h.natDegree) := by
  obtain ⟨B,γ,hB,hγ,h⟩ := Arxiv.corollary_C_3 F hi hr hp
  refine ⟨B,γ,hB,hγ,fun g hg a ha => upper ?_⟩
  simp only [Function.comp_def,residue_fraction hg]
  exact h g hg a ha

end FunctionFieldBourgain.AtInfinity
