import FunctionFieldBourgain.Blocks

/-! Proposition B.2. Apply the cited inverse theorem on short blocks
of length m = floor (2Δ/k), after the shadow expansion. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {p : ℕ} [Fact p.Prime]
  {r : ι → ℕ}

theorem shift_close {β : Torus F} {g : F[X]} (hg : g.Monic) {m : ℕ} (hh : Close m β) :
    Close (m-g.natDegree) (multiplyFreq β g) := by
  intro y hy
  by_cases h : g.natDegree ≤ m
  · have he := deg_reassemble hg h (mem_ball.mp hy) (b:=0) (by simp)
    rw [add_zero] at he
    exact hh _ (mem_ball.mpr he)
  · have hh' := mem_ball.mp hy
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)] at hh'
    have hz : y = 0 := by
      by_contra hz
      rw [degree_eq_natDegree hz] at hh'
      have : y.natDegree < 0 := WithBot.coe_lt_coe.mp hh'
      omega
    simp [hz]

theorem shift_gap {β : Torus F} {g : F[X]} (hg : g.Monic) {k n d : ℕ}
    (hd : CoeffGap (k*n) d β) (ht : d < k*(n-g.natDegree)) :
    CoeffGap (k*(n-g.natDegree)) d (multiplyFreq β (g^k)) := by
  rw [Nat.mul_sub] at ht ⊢
  have hdeg : (g^k).natDegree = k*g.natDegree := natDegree_pow _ _
  have hm := hg.pow k
  have hb : (g^k).natDegree ≤ k*n-d := by omega
  refine ⟨?_,?_⟩
  · rw [show k*n-k*g.natDegree-(d+1) = k*n-(d+1)-(g^k).natDegree by omega]
    exact shift_close hm hd.1
  · intro hh
    apply hd.2
    intro x hx
    obtain ⟨hu,hr⟩ := div_bounds hm hb (mem_ball.mp hx)
    have h₁ := hd.1.mono (show (g^k).natDegree ≤ k*n-(d+1) by omega) _ (mem_ball.mpr hr)
    rw [show k*n-d-(g^k).natDegree = k*n-k*g.natDegree-d by omega] at hu
    have h₂ : β (g^k*(x /ₘ g^k)) = 0 := hh _ (mem_ball.mpr hu)
    have he := congrArg β (modByMonic_add_div x (g^k))
    rw [map_add,h₁,h₂,add_zero] at he
    exact he.symm

/-- Inverse form of Proposition B.2. Its two constants give the exponent
and the implicit factor in the direct decay formulation. -/
def ShortInverse (F : Type*) [Field F] [Fintype F] (p : ℕ) (r : ι → ℕ) :=
  ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ (n d : ℕ), d < n → ∀ (β : ι → Torus F) (η : ℝ), 0 ≤ η →
    threshold F η ≤ ‖weyl r n β‖ₑ →
    ∀ i, StarMax p r i → CoeffGap (r i*n) d (β i) → (d:ℝ) ≤ U*η + V

/-- The single instance of the preliminary inverse estimate used in
Proposition B.2 and Theorem C.1. For this stage the constants may
depend on the fixed tolerance 1/3. -/
def Preliminary (F : Type*) [Field F] [Fintype F] (p : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (r : κ → ℕ), Injective r → (∀ i, 0 < r i) →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ (α : κ → Torus F) (η : ℝ), 0 ≤ η → η ≤ c*n →
      threshold F η ≤ ‖weyl r n α‖ₑ →
      ∀ i, StarMax p r i →
        ∃ g : F[X], Reduced g (roundFrac (α i) g) ∧ (g.natDegree:ℝ) ≤ 1/3*n+C*η ∧
          Accuracy (r i) n (1/3*n+C*η) (α i) g

omit [Fact p.Prime] in
theorem LLW.preliminary (hl : LLW F p) : Preliminary F p := by
  intro κ _ r hi hr
  obtain ⟨c,C,hc,hC,h⟩ := hl _ r hi hr
  exact ⟨c,C,hc,hC,h (1/3) (by norm_num)⟩

variable [CharP F p]

theorem short_scale_fixed (hl : Preliminary F p) (hi : Injective r) (hr : ∀ i, 0 < r i) :
    ShortInverse F p r := by
  obtain ⟨c,C,hc,hC,N,hN⟩ := hl _ (shadowMap p r) Subtype.val_injective shadow_pos
  let κ := min c (1/(3*C))
  have hκ : 0 < κ := by unfold κ; positivity
  let R : ℝ := maxR r
  have hR : 0 < R := Nat.cast_pos.mpr (maxR_pos _)
  refine ⟨R/κ,R*(N+5),by positivity,by positivity,?_⟩
  intro n d hd β η hη he i hs hg
  by_cases h₁ : r i = 1
  · have hv : ¬ Close n (β i) := fun h => hg.2 (h.mono (by rw [h₁,one_mul];omega))
    rw [linear_vanish hi hr hs h₁ β hv,enorm_zero] at he
    exact ((threshold_pos F η).not_ge he).elim
  have hk : 2 ≤ r i := by have := hr i; omega
  let m := 2*d / r i
  have hm : m ≤ d := (Nat.div_le_iff_le_mul_add_pred (hr i)).mpr
    (by nlinarith)
  have hm' : m ≤ n := hm.trans hd.le
  have hdm : 2*d < (m+1)*r i := (Nat.div_lt_iff_lt_mul (hr i)).mp (Nat.lt_succ_self _)
  have h₀ : (m:ℝ) ≤ N+4 + η/κ := by
    by_contra! h₀
    have h₁ : (N:ℝ)+4 < m := by linarith [show 0 ≤ η/κ by positivity]
    have hN' : N + 4 < m := by exact_mod_cast h₁
    have hu : η < m*κ := (div_lt_iff₀ hκ).mp (by linarith [show (0:ℝ) ≤ N by positivity])
    have hv : η ≤ c*m := by
      rw [mul_comm] at hu
      exact hu.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have hκ' : κ*(3*C) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hL : (1:ℝ)/3*m+C*η ≤ 2*m/3 := by
      linarith [mul_le_mul_of_nonneg_right hκ' (show (0:ℝ) ≤ m by positivity),
        mul_lt_mul_of_pos_left hu hC]
    have hdm' : 3*d+2*m < 3*(r i*m) := by
      have ht := Nat.mul_le_mul_right (m-1) hk
      rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one] at ht
      have h₁ := Nat.le_mul_of_pos_right (r i) (show 0 < m by omega)
      nlinarith
    have hL' : (d:ℝ) + (1/3*m+C*η) < (r i:ℝ)*m := by
      have ht : (3:ℝ)*d+2*m < 3*((r i:ℝ)*m) := by exact_mod_cast hdm'
      linarith
    let g : F[X] := X^(n-m)
    have hgm : g.Monic := monic_X_pow _
    have hgd : g.natDegree = n-m := natDegree_X_pow _
    have hmn : n-g.natDegree = m := by omega
    obtain ⟨z,_,hz⟩ := big_block hgm (by omega : g.natDegree ≤ n) (character r β)
    rw [hmn,av_expand p] at hz
    let j := liftIndex p hr i
    obtain ⟨a,ha,ha',hu'⟩ := hN m (by omega) _ η hη hv (he.trans hz) j (hs.lift hr)
    have hap : Approx (r i) m (1/3*m+C*η) (multiplyFreq (β i) (g^(r i))) := by
      rw [← top_coefficient hi hr hs β g z]
      exact ⟨a,ha.1,ha',hu'⟩
    have hgap := shift_gap hgm hg (by rw [hmn]; omega)
    rw [hmn] at hgap
    have heq := gap_obstruction hgap hap hL'
    linarith [show (m:ℝ) ≤ d by exact_mod_cast hm,show (0:ℝ) ≤ d by positivity]
  have hd' : (2:ℝ)*d < ((m:ℝ)+1)*R := by
    have hh := hdm.trans_le (Nat.mul_le_mul_left _ (maxR_le r i))
    unfold R; exact_mod_cast hh
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left h₀ hR.le,show (0:ℝ) ≤ d by positivity]


theorem short_scale_bound (hl : LLW F p) (hi : Injective r) (hr : ∀ i, 0 < r i) :
    ShortInverse F p r := short_scale_fixed hl.preliminary hi hr

theorem smallbeta_inverse (hl : LLW F p) (hi : Injective r) (hr : ∀ i, 0 < r i) :
    ∃ A t : ℝ≥0∞, A ≠ ∞ ∧ t < 1 ∧ ∀ (n d : ℕ), d < n → ∀ (β : ι → Torus F) i,
      StarMax p r i → CoeffGap (r i*n) d (β i) → ‖weyl r n β‖ₑ ≤ A*t^d := by
  obtain ⟨U,V,hU,_,h⟩ := short_scale_bound hl hi hr
  let δ := 1/(2*U)
  have ht : 0 < δ := by unfold δ; positivity
  let M := ⌈2*V⌉₊ + 1
  refine ⟨(threshold F δ ^ M)⁻¹,threshold F δ,
    ENNReal.inv_ne_top.mpr (pow_ne_zero _ (threshold_pos _ _).ne'),threshold_lt ht,?_⟩
  intro n d hd β i hs hg
  apply absorb_small ht M d
  intro hm
  have hm' : 2*V < d := (Nat.le_ceil _).trans_lt (by exact_mod_cast hm)
  by_contra! hu
  have h₁ := h n d hd β (δ*d) (by positivity) hu.le i hs hg
  have he : U*(δ*d) = d/2 := by unfold δ; field_simp
  linarith

end FunctionFieldBourgain
