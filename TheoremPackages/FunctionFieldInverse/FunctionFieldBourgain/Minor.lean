import FunctionFieldBourgain.WeylStatements

/-! Section 7, the minor arc estimate from Corollary C.2. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {r : ι → ℕ}

omit [Fintype F] in
theorem accuracy_residue {α : Torus F} {g : F[X]} {k n : ℕ} {L : ℝ}
    (hg : g.Monic) (ha : Accuracy k n L α g) {x : F[X]}
    (hx : x ≠ 0) (hl : (x.natDegree:ℝ)+1+L ≤ (k:ℝ)*n + g.natDegree) :
    α x = roundFrac α g x := by
  have he : α (g * (x /ₘ g)) = 0 := by
    by_cases hz : x /ₘ g = 0
    · simp [hz]
    apply ha _ hz
    have hd : g.natDegree ≤ x.natDegree := by
      by_contra! ht
      have hv := div_modByMonic_unique (f:=x) 0 x hg ⟨by simp,by
        rw [degree_eq_natDegree hx,degree_eq_natDegree hg.ne_zero]
        exact WithBot.coe_lt_coe.mpr ht⟩
      exact hz hv.1
    rw [natDegree_divByMonic x hg,Nat.cast_sub hd]
    linarith
  have hh := congrArg α (modByMonic_add_div x g)
  rw [map_add,he,add_zero] at hh
  exact hh.symm

theorem count_exponents (hi : Injective r) (hr : ∀ i, 0 < r i) :
    Fintype.card ι ≤ maxR r := by
  have hh := card_le_card_of_injOn (s:=univ) (t:=range (maxR r)) (fun i => r i-1)
    (fun i _ => mem_range.mpr (by dsimp; have := hr i; have := maxR_le r i; omega))
    (fun i _ j _ h => hi (by dsimp at h; have := hr i; have := hr j; omega))
  simpa using hh

theorem slack_ge (r : ι → ℕ) (n : ℕ) : n ≤ 4 * (maxR r)^2 * slack r n := by
  let b := 4 * (maxR r)^2
  have hb : 0 < b := Nat.mul_pos (by norm_num) (pow_pos (maxR_pos _) _)
  have hh : n-1 < ((n-1)/b+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  unfold slack
  rw [mul_comm]
  exact Nat.le_of_pred_lt hh

theorem major_of_approx (hi : Injective r) (hr : ∀ i, 0 < r i)
    {n : ℕ} (hn : 0 < n) {L : ℝ} (hl₀ : 0 ≤ L)
    (hl : 16 * (maxR r:ℝ)^2 * L ≤ n)
    {α : ι → Torus F} (ha : ∀ i, Approx (r i) n L (α i)) : Major r n α := by
  choose g hgm hgd hga using ha
  let β (i) := roundFrac (α i) (g i)
  choose h hh using fun i => reduce (hgm i) (roundFrac_killed (α i) (hgm i))
  have hd (i) : (h i).natDegree ≤ (g i).natDegree :=
    natDegree_le_of_dvd ((hh i).2.2 _ (roundFrac_killed _ (hgm i))) (hgm i).ne_zero
  obtain ⟨hm,hk,_,hs⟩ := lcm_denominator hh
  obtain ⟨s,hsl,hβ⟩ := height_of_denom hm hk
  refine ⟨s,?_,β,mem_centers.mpr hβ,?_⟩
  · have hs' : (s:ℝ) ≤ (maxR r:ℝ) * L := by
      have hsg := hsl.trans hs
      have hfa : (s:ℝ) ≤ ∑ i, ((h i).natDegree:ℝ) := by exact_mod_cast hsg
      apply hfa.trans
      apply le_trans (sum_le_sum (fun i _ => (Nat.cast_le.mpr (hd i)).trans (hgd i)))
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_exponents hi hr)) hl₀
    have hR : (0:ℝ) < maxR r := Nat.cast_pos.mpr (maxR_pos _)
    have ht := mul_le_mul_of_nonneg_left hs' (show (0:ℝ) ≤ 16 * maxR r by positivity)
    have hu : (8:ℝ) * maxR r * s < n := by
      have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
      nlinarith
    exact Nat.succ_le_of_lt (by exact_mod_cast hu)
  · intro i x hx
    by_cases hz : x = 0
    · simp [hz]
    have hv := mem_ball.mp hx
    rw [degree_eq_natDegree hz] at hv
    have hv' : x.natDegree < r i*n - slack r n := WithBot.coe_lt_coe.mp hv
    have hx' : (x.natDegree:ℝ)+1 + slack r n ≤ (r i:ℝ)*n := by
      exact_mod_cast (show x.natDegree+1+slack r n ≤ r i*n by omega)
    have hR : (0:ℝ) < maxR r := Nat.cast_pos.mpr (maxR_pos _)
    have ht : (n:ℝ) ≤ 4*(maxR r:ℝ)^2*slack r n := by exact_mod_cast slack_ge r n
    have hg : L ≤ (slack r n:ℝ) := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 16*(maxR r:ℝ)^2 by positivity)
      nlinarith [show (0:ℝ) ≤ 4*(maxR r:ℝ)^2*slack r n by positivity]
    exact sub_eq_zero.mpr (accuracy_residue (hgm i) (hga i) hz
      (by linarith [Nat.cast_nonneg (α:=ℝ) (g i).natDegree]))

theorem minorarcestimate (hi : Injective r) (hr : ∀ i, 0 < r i) (hc : Simultaneous F r) :
    ∃ E u : ℝ≥0∞, E ≠ ∞ ∧ u < 1 ∧ MinorDecay F r E u := by
  obtain ⟨c,C,D,hc,hC,hD,N,h⟩ := hc
  let R : ℝ := maxR r
  have hR : 0 < R := Nat.cast_pos.mpr (maxR_pos _)
  let δ := min (c/2) (1/(32*C*R^2))
  have hδ : 0 < δ := by unfold δ; positivity
  let M := max N ⌈32*R^2*D⌉₊
  refine ⟨(threshold F δ ^ M)⁻¹,threshold F δ,
    ENNReal.inv_ne_top.mpr (pow_ne_zero _ (threshold_pos _ _).ne'),threshold_lt hδ,?_⟩
  intro n hn α hm
  apply absorb_small hδ M n
  intro hn'
  have hn₁ := (le_max_left _ _).trans hn'
  have hn₂ : 32*R^2*D ≤ n := Nat.ceil_le.mp ((le_max_right _ _).trans hn')
  have h₁ : δ ≤ c := (min_le_left _ _).trans (by linarith)
  have h₂ : δ * (32*C*R^2) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  by_contra! h₀
  have h₃ := h n hn₁ α (δ*n) (by positivity) (mul_le_mul_of_nonneg_right h₁ (by positivity)) h₀.le
  apply hm
  apply major_of_approx hi hr hn (by positivity) _ h₃
  change 16 * R^2 * (C * (δ*n) + D) ≤ n
  have ht := mul_le_mul_of_nonneg_right h₂ (show (0:ℝ) ≤ n by positivity)
  linarith

end FunctionFieldBourgain
