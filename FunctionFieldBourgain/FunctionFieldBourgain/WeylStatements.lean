import FunctionFieldBourgain.Denominator

/-! Appendices B and C. The Weyl estimates are expressed in residue
coordinates. For the applications, polynomial parts may be dropped.
All scales are natural numbers and the losses η, ε, C, D are real. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

def threshold (F : Type*) [Fintype F] (η : ℝ) : ℝ≥0∞ :=
  (Fintype.card F:ℝ≥0∞)^(-η)

theorem threshold_lt {δ : ℝ} (hδ : 0 < δ) : threshold F δ < 1 :=
  ENNReal.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast Fintype.one_lt_card (α:=F)) (neg_lt_zero.mpr hδ)

theorem threshold_pos (F : Type*) [Field F] [Fintype F] (δ : ℝ) : 0 < threshold F δ := by
  have hq : (1 : ℝ≥0∞) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α:=F)
  exact (bot_le (a:=(Fintype.card F:ℝ≥0∞)^(-δ-1))).trans_lt
    (ENNReal.rpow_lt_rpow_of_exponent_lt hq (by finiteness) (by linarith))

omit [Field F] in
theorem threshold_pow (F : Type*) [Fintype F] (δ : ℝ) (n : ℕ) :
    threshold F (δ*n) = threshold F δ ^ n := by
  unfold threshold
  rw [← neg_mul,ENNReal.rpow_mul_natCast]

theorem weyl_le_one (r : ι → ℕ) (n : ℕ) (α : ι → Torus F) :
    ‖weyl r n α‖ₑ ≤ 1 := by
  have ht : ‖weyl r n α‖ ≤ 1 := by
    rw [weyl,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity))
    simp only [phase_norm,sum_const,nsmul_eq_mul,card_ball,Nat.cast_pow,mul_one,inv_pow]
    rw [inv_mul_cancel₀ (by positivity)]
  simpa only [ofReal_norm,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ht

/-- Quantifying the harmless enlargement of constants at small scales. -/
theorem absorb_small {δ : ℝ} (hδ : 0 < δ) (N : ℕ) (k : ℕ) (r : ι → ℕ)
    (n : ℕ) (α : ι → Torus F) (h : N ≤ k → ‖weyl r n α‖ₑ ≤ threshold F (δ*k)) :
    ‖weyl r n α‖ₑ ≤ (threshold F δ ^ N)⁻¹ * threshold F δ ^ k := by
  have ht := threshold_lt (F:=F) hδ
  have hu := threshold_pos F δ
  have hv : threshold F δ ^ N ≠ ∞ := (pow_le_one₀ (by positivity) ht.le).trans_lt
    (by simp : (1:ℝ≥0∞) < ∞) |>.ne
  rcases le_total N k with hh|hh
  · rw [threshold_pow] at *
    exact (h hh).trans (le_mul_of_one_le_left (by positivity)
      (ENNReal.one_le_inv.mpr (pow_le_one₀ (by positivity) ht.le)))
  · apply (weyl_le_one _ _ _).trans
    rw [← ENNReal.div_eq_inv_mul]
    exact (ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl hv)).mpr
      (by rw [one_mul]; exact pow_le_pow_of_le_one (by positivity) ht.le hh)

/-- Testing the inequality ord(gα−a) < −kn + L after choosing a to
be the polynomial part of gα. -/
def Accuracy (k n : ℕ) (L : ℝ) (α : Torus F) (g : F[X]) :=
  ∀ f : F[X], f ≠ 0 → (f.natDegree:ℝ) + 1 + L ≤ (k:ℝ)*n → α (g*f) = 0

def Approx (k n : ℕ) (L : ℝ) (α : Torus F) :=
  ∃ g : F[X], g.Monic ∧ (g.natDegree:ℝ) ≤ L ∧ Accuracy k n L α g

/-- Rational part a/g with a the polynomial part of gα. -/
def roundFrac (α : Torus F) (g : F[X]) : Torus F := α.comp (modByMonicHom g)

omit [Fintype F] in
theorem roundFrac_killed (α : Torus F) {g : F[X]} (hg : g.Monic) :
    Kills g (roundFrac α g) := by
  intro f hf
  simp [roundFrac,(modByMonic_eq_zero_iff_dvd hg).mpr hf]

def Below (p j k : ℕ) := ¬ p ∣ Nat.choose k j

def InShadow (p : ℕ) (r : ι → ℕ) (j : ℕ) := 0 < j ∧ ∃ i, Below p j (r i)

def StarMax (p : ℕ) (r : ι → ℕ) (i : ι) :=
  ¬ p ∣ r i ∧ (∀ ν : ℕ, 0 < ν → ¬ InShadow p r (p^ν * r i)) ∧
  ∀ j, Below p (r i) (r j) → r i = r j

/-- Theorem B.1, Lê–Liu–Wooley Theorem 3.1, in residue coordinates.
For losses below kn the numerator is the unique polynomial part. For larger
losses g = 1 suffices. -/
def LLW (F : Type*) [Field F] [Fintype F] (p : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (r : κ → ℕ), Injective r → (∀ i, 0 < r i) →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ (α : κ → Torus F) (η : ℝ), 0 ≤ η → η ≤ c*n →
      threshold F η ≤ ‖weyl r n α‖ₑ →
      ∀ i, StarMax p r i →
        ∃ g : F[X], Reduced g (roundFrac (α i) g) ∧ (g.natDegree:ℝ) ≤ ε*n+C*η ∧
          Accuracy (r i) n (ε*n+C*η) (α i) g

/-- Theorem C.1, the ε-free estimate at maximal shadow exponents. -/
def EpsilonFree (F : Type*) [Field F] [Fintype F] (p : ℕ) :=
  ∀ (κ : Type) [Fintype κ] (r : κ → ℕ), Injective r → (∀ i, 0 < r i) →
    ∃ c C D : ℝ, 0 < c ∧ 0 < C ∧ 0 < D ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ (α : κ → Torus F) (η : ℝ), 0 ≤ η → η ≤ c*n →
      threshold F η ≤ ‖weyl r n α‖ₑ →
      ∀ i, StarMax p r i → Approx (r i) n (C*η+D) (α i)

/-- Corollary C.2, simultaneous formulation of the individual
approximations at exponents prime to p. -/
def Simultaneous (F : Type*) [Field F] [Fintype F] (r : ι → ℕ) :=
  ∃ c C D : ℝ, 0 < c ∧ 0 < C ∧ 0 < D ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ (α : ι → Torus F) (η : ℝ), 0 ≤ η → η ≤ c*n →
      threshold F η ≤ ‖weyl r n α‖ₑ →
      ∀ i, Approx (r i) n (C*η+D) (α i)

end FunctionFieldBourgain
