import GroupIntersective.Inheritance

/-! Section 5. The density increment scheme, Proposition 5.1.
The common difference is exactly λ(q), and indexing the progression
by [1,n] identifies its density with that of the inverse image. -/
noncomputable section
open Real Polynomial Finset
namespace GroupIntersective

def exponent (ε : ℝ) := 1 / (2 + 2*ε)
def modulusExponent (ε : ℝ) := (2 + ε) / (2 + 2*ε)
def F (ε X : ℝ) := (log X)^(exponent ε)
def loss (α : ℝ) := log (1/α)

structure Constants where
  c : ℝ
  C : ℝ
  D : ℝ
  d : ℝ
  hc : 0 < c
  hc' : c < 1/10
  hC : 10 < C
  hD : 0 < D
  hd : 0 < d

/-- The two progression alternatives of Proposition 5.1. -/
def Increment (K : Constants) (ε X Y α β : ℝ) : Prop :=
  (K.c < α ∧ α^K.C * X ≤ Y ∧ α + α^K.C ≤ β) ∨
  (α ≤ K.c ∧ ∃ j : ℕ, 1 ≤ j ∧ (j:ℝ) ≤ 2 * loss α ∧
    X * exp (-K.D * (loss α)^(1+ε) * j) ≤ Y ∧ α * (1 + K.d)^j ≤ β)

def box (X : ℝ) : Finset ℤ := Icc 1 ⌊X⌋

def density (A : Finset ℤ) (X : ℝ) := (A.card:ℝ) / X

def pullback (A : Finset ℤ) (x : ℤ) (s n : ℕ) : Finset ℤ :=
  (Icc 1 (n:ℤ)).filter (fun y => x + (s:ℤ)*y ∈ A)

def Progression (X : ℝ) (x : ℤ) (s n : ℕ) : Prop :=
  ∀ y ∈ Icc 1 (n:ℤ), x + (s:ℤ)*y ∈ box X

/-- The uniform density increment stated in Proposition 5.1.
The analytic proof in Sections 6–12 is required to establish this predicate. -/
def Scheme {h : ℤ[X]} (hi : IsIntersective h) (ε : ℝ) (K : Constants) : Prop :=
  ∀ (X : ℝ) (ℓ : ℕ) (A : Finset ℤ), K.C ≤ X → 0 < ℓ →
    (ℓ:ℝ) ≤ exp ((log X)^(modulusExponent ε)) →
    A ⊆ box X → Avoids (auxiliary hi ℓ) ↑A →
    let α := density A X
    0 < α → α ≤ 2/3 →
    (α ≤ K.c ∧ α ≤ exp (-K.c * F ε X)) ∨
      ∃ (q n : ℕ) (x : ℤ), 0 < q ∧ 0 < n ∧ Progression X x (scale hi q) n ∧
        Increment K ε X n α (density (pullback A x (scale hi q) n) n)

def Proposition_5_1 {h : ℤ[X]} (hi : IsIntersective h) (ε : ℝ) : Prop :=
  ∃ K : Constants, Scheme hi ε K

theorem Increment.positive {K : Constants} {ε X Y α β : ℝ} (h : Increment K ε X Y α β)
    (ha : 0 < α) : 0 < β := by
  rcases h with ⟨_,_,hβ⟩ | ⟨_,j,_,_,_,hβ⟩
  · exact lt_of_lt_of_le (by positivity) hβ
  · have hd := K.hd
    exact lt_of_lt_of_le (by positivity) hβ

theorem exponent_bounds {ε : ℝ} (he : 0 < ε) :
    0 < exponent ε ∧ exponent ε < 1/2 := by
  exact ⟨by unfold exponent; positivity, one_div_lt_one_div_of_lt (by norm_num) (by linarith)⟩

theorem exponent_mul {ε : ℝ} (he : 0 < ε) : exponent ε * (1+ε) = 1/2 := by
  unfold exponent
  field_simp

theorem modulusExponent_eq {ε : ℝ} (he : 0 < ε) : modulusExponent ε = 1/2 + exponent ε := by
  unfold modulusExponent exponent
  field_simp
  ring

namespace Constants
variable (K : Constants)

def cost := -K.C * log K.c + K.D
def gain := log (1 + min (K.c^K.C) K.d)

theorem neglog_pos : 0 < -K.C * log K.c :=
  mul_pos_of_neg_of_neg (by linarith [K.hC]) (log_neg K.hc (by linarith [K.hc']))

theorem cost_pos : 0 < K.cost := add_pos K.neglog_pos K.hD

theorem gain_pos : 0 < K.gain :=
  log_pos (lt_add_of_pos_right _ (lt_min (rpow_pos_of_pos K.hc _) K.hd))

theorem log_loss {ε X α : ℝ} (he : 0 < ε) (hX : 1 ≤ log X)
    (ha : 0 < α) (hu : α ≤ 1) (hl : exp (-K.c * F ε X) < α) :
    (loss α)^(1+ε) ≤ (log X)^((1:ℝ)/2) := by
  have hx : 0 ≤ log X := by linarith
  have hb := (lt_log_iff_exp_lt ha).mpr hl
  have hα : loss α ≤ F ε X := by
    unfold loss
    rw [one_div,log_inv]
    linarith [mul_le_of_le_one_left (show 0 ≤ F ε X by unfold F; positivity)
      (by linarith [K.hc'] : K.c ≤ 1)]
  have hn : 0 ≤ loss α := log_nonneg ((le_div_iff₀ ha).mpr (by simpa using hu))
  refine (rpow_le_rpow hn hα (by positivity : (0:ℝ) ≤ 1+ε)).trans_eq ?_
  rw [F, ← rpow_mul hx,exponent_mul he]

/-- Bounds for y and log R in (5.2). The large-density option costs
a fixed amount. In option (2) the costs are proportional to j. -/
theorem increment_logs {ε X Y α β : ℝ} (he : 0 < ε) (hX : 1 ≤ log X)
    (hx : 0 < X) (_hy : 0 < Y) (ha : 0 < α) (hu : α ≤ 1)
    (hl : exp (-K.c * F ε X) < α) (h : Increment K ε X Y α β) :
    ∃ j : ℕ, 1 ≤ j ∧
      log X - log Y ≤ K.cost * (log X)^((1:ℝ)/2) * j ∧
      log α + K.gain * j ≤ log β := by
  have hs : 1 ≤ (log X)^((1:ℝ)/2) := Real.one_le_rpow hX (by norm_num)
  have hc := K.cost_pos
  have hc' : 0 ≤ K.C := by linarith [K.hC]
  rcases h with ⟨hch,hlen,hdens⟩ | ⟨_,j,hj,_,hlen,hdens⟩
  · refine ⟨1,le_rfl,?_,?_⟩
    · have ht := log_le_log (by positivity) hlen
      rw [log_mul (by positivity) hx.ne',log_rpow ha] at ht
      rw [Nat.cast_one, mul_one]
      refine le_trans ?_ (le_mul_of_one_le_right hc.le hs)
      unfold cost
      linarith [mul_le_mul_of_nonneg_left (log_le_log K.hc hch.le) hc',K.hD]
    · have hm : min (K.c^K.C) K.d ≤ α^K.C :=
        (min_le_left _ _).trans (rpow_le_rpow K.hc.le hch.le hc')
      have hp := K.hc
      have hd := K.hd
      have hh : α * (1 + min (K.c^K.C) K.d) ≤ β := by
        rw [mul_add,mul_one]
        exact le_trans (add_le_add le_rfl ((mul_le_of_le_one_left (by positivity) hu).trans hm)) hdens
      rw [Nat.cast_one,mul_one,gain,← log_mul ha.ne' (by positivity)]
      exact log_le_log (by positivity) hh
  · refine ⟨j,hj,?_,?_⟩
    · have ht := log_le_log (by positivity) hlen
      rw [log_mul hx.ne' (by positivity),log_exp] at ht
      calc
        _ ≤ K.D * (loss α)^(1+ε) * j := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul
          (le_add_of_nonneg_left K.neglog_pos.le) (K.log_loss he hX ha hu hl)
          (rpow_nonneg (log_nonneg ((le_div_iff₀ ha).mpr (by simpa using hu)) : 0 ≤ loss α) _) hc.le)
          (by positivity)
    · have hp := K.hc
      have hd := K.hd
      have hl' := log_le_log (by positivity) hdens
      rw [log_mul ha.ne' (by positivity),log_pow,mul_comm (j:ℝ)] at hl'
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (log_le_log (by positivity)
        (add_le_add le_rfl (min_le_right _ _))) (by positivity))).trans hl'

end Constants
end GroupIntersective
