import FunctionFieldBourgain.Minor

/-! Corollary C.3. A very good approximation to a small coefficient
must have zero numerator, forcing Δ ≤ Cη+D. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {r : ι → ℕ}

def CoeffGap (m d : ℕ) (β : Torus F) := Close (m-(d+1)) β ∧ ¬ Close (m-d) β

theorem zero_numerator {β : Torus F} {g : F[X]} (hg : g.Monic)
    (hc : Close g.natDegree β) : roundFrac β g = 0 := by
  apply LinearMap.ext
  intro x
  have hh := degree_modByMonic_lt x hg
  rw [degree_eq_natDegree hg.ne_zero] at hh
  exact hc _ (mem_ball.mpr hh)

theorem gap_obstruction {β : Torus F} {n k d : ℕ} {L : ℝ}
    (hd : CoeffGap (k*n) d β) (ha : Approx k n L β)
    (hs : (d:ℝ)+L < (k:ℝ)*n) : d < L := by
  obtain ⟨g,hg,h₁,h₂⟩ := ha
  have hh : d + g.natDegree < k*n := by
    have hh : (d:ℝ) + g.natDegree < (k:ℝ) * n := by linarith
    exact_mod_cast hh
  have hz := zero_numerator hg (hd.1.mono (show g.natDegree ≤ k*n-(d+1) by omega))
  by_contra! h
  apply hd.2
  intro x hx
  by_cases ht : x = 0
  · simp [ht]
  have hx' := mem_ball.mp hx
  rw [degree_eq_natDegree ht] at hx'
  have ht' : x.natDegree < k*n - d := WithBot.coe_lt_coe.mp hx'
  have hu : (x.natDegree:ℝ)+1+d ≤ (k:ℝ)*n := by
    exact_mod_cast (show x.natDegree+1+d ≤ k*n by omega)
  rw [accuracy_residue hg h₂ ht (by linarith [Nat.cast_nonneg (α:=ℝ) g.natDegree]),hz]
  rfl

theorem smallbeta_inverse_ultimate (hr : ∀ i, 0 < r i) (hc : Simultaneous F r) :
    ∃ A t : ℝ≥0∞, A ≠ ∞ ∧ t < 1 ∧
      ∀ (n : ℕ) (β : ι → Torus F) (i : ι) d, CoeffGap (r i*n) d (β i) → 2*d < n →
      ‖weyl r n β‖ₑ ≤ A*t^d := by
  obtain ⟨c,C,D,hc,hC,hD,N,h⟩ := hc
  let δ := min c (1/(2*C))
  have hδ : 0 < δ := by unfold δ; positivity
  let M := max N ⌈2*D⌉₊
  refine ⟨(threshold F δ ^ M)⁻¹,threshold F δ,
    ENNReal.inv_ne_top.mpr (pow_ne_zero _ (threshold_pos _ _).ne'),threshold_lt hδ,?_⟩
  intro n β i d hd hn
  apply absorb_small hδ M d
  intro hm
  have h₁ : d ≤ n := by omega
  have h₂ : 2*D ≤ d := Nat.ceil_le.mp ((le_max_right _ _).trans hm)
  have h₃ : δ * (2*C) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₄ : C*(δ*d)+D ≤ d := by
    linarith [mul_le_mul_of_nonneg_right h₃ (show (0:ℝ) ≤ d by positivity)]
  have he : δ*d ≤ c*n :=
    mul_le_mul (min_le_left _ _) (Nat.cast_le.mpr h₁) (by positivity) hc.le
  by_contra! hu
  have ha := h n (((le_max_left _ _).trans hm).trans h₁) β (δ*d) (by positivity) he hu.le i
  have hs : 2*(d:ℝ) < (r i:ℝ)*n := by
    exact_mod_cast hn.trans_le (Nat.le_mul_of_pos_left _ (hr i))
  exact h₄.not_gt (gap_obstruction hd ha (by linarith))

theorem oscillatory_decay (hr : ∀ i, 0 < r i) (hc : Simultaneous F r) :
    ∃ A t : ℝ≥0∞, A ≠ ∞ ∧ t < 1 ∧ OscillatoryDecay F r A t := by
  obtain ⟨A,t,hA,ht,h⟩ := smallbeta_inverse_ultimate hr hc
  refine ⟨A,t,hA,ht,?_⟩
  rintro n β d ⟨h₁,h₂⟩ hd
  unfold InBox at h₂
  obtain ⟨i,hi⟩ := not_forall.mp h₂
  exact h n β i d ⟨h₁ i,hi⟩ hd

end FunctionFieldBourgain
