import FunctionFieldBourgain.Menshov

/-! Section 9, the passage from a maximal to an oscillation inequality,
and Section 10, reversal and padding of the small scales. -/
noncomputable section
namespace FunctionFieldBourgain
open Finset Function
open scoped ENNReal

/-- `shell` is the identity from Plancherel on the disjoint differences
of the nested Fourier supports. `restrict` records the monotone projection
identity applied to one oscillation block. -/
structure Projections {G : Type*} (D : ℕ → (G → ℂ) → G → ℂ) (N : ℕ) : Prop where
  vanishes : ∀ n, n < N → ∀ g, D n g = 0
  finite : ∀ n g, HasFiniteSupport g → HasFiniteSupport (D n g)
  contraction : ∀ n g, HasFiniteSupport g → mass (D n g) ≤ mass g
  shell : ∀ m n, N ≤ m → m ≤ n → ∀ g, HasFiniteSupport g →
    mass (D m g - D n g) + mass (D n g) ≤ mass (D m g)
  restrict : ∀ l n r, N ≤ l → l ≤ n → n ≤ r → ∀ g, HasFiniteSupport g →
    D n (D l g - D r g) = D n g - D r g

variable {G : Type*} {D : ℕ → (G → ℂ) → G → ℂ} {N : ℕ}

def peak (D : ℕ → (G → ℂ) → G → ℂ) (N : ℕ) (g : G → ℂ) (x : G) :=
  ⨆ n : ℕ, ⨆ _ : N ≤ n, ‖D n g x‖ₑ^2

def Dmax (D : ℕ → (G → ℂ) → G → ℂ) (N : ℕ) (C : ℝ≥0∞) : Prop :=
  ∀ g, HasFiniteSupport g → (∑' x, peak D N g x) ≤ C * mass g

theorem Projections.peak_le (h : Projections D N) (g : G → ℂ) (x : G) (n : ℕ) :
    ‖D n g x‖ₑ^2 ≤ peak D N g x := by
  by_cases hn : N ≤ n
  · exact le_iSup₂_of_le n hn le_rfl
  · simp [h.vanishes n (lt_of_not_ge hn)]

theorem Projections.block_le (h : Projections D N) {C} (hc : Dmax D N C)
    {g : G → ℂ} (hg : HasFiniteSupport g) {l r : ℕ} (hl : N ≤ l) :
    ∑' x, block l r (fun n => D n g x) ≤ C * mass (D l g - D r g) := by
  apply le_trans _ (hc _ ((h.finite _ _ hg).sub (h.finite _ _ hg)))
  refine ENNReal.tsum_le_tsum fun x => iSup₂_le fun n hn => ?_
  obtain ⟨ha,hb⟩ := mem_Ico.mp hn
  apply le_trans _ (h.peak_le _ x n)
  rw [h.restrict l n r hl ha hb.le g hg]
  exact le_refl _

theorem Projections.crossing_le (h : Projections D N) {C} (hc : Dmax D N C)
    {g : G → ℂ} (hg : HasFiniteSupport g) (l r : ℕ) :
    ∑' x, block l r (fun n => D n g x) ≤ 8 * (C * mass g) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (hc g hg) (by positivity))
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => iSup₂_le fun n _ => ?_
  apply (enorm_sub_sq_le _ _).trans
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (h.peak_le _ _ n) (h.peak_le _ _ r)) (by positivity))
  exact le_of_eq (by ring)

theorem Drosc (h : Projections D N) {C} (hc : Dmax D N C)
    {g : G → ℂ} (hg : HasFiniteSupport g) (τ : Times) (m : ℕ) :
    ∑' x, oscillation τ m (fun n => D n g x) ≤ 9 * C * mass g := by
  let V (i) := ∑' x, oscillation τ i (fun n => D n g x)
  have hz (i) (hi : τ.t i < N) : V i = 0 := by
    have he (x) := osc_congr (τ:=τ) (m:=i) (z:=fun n => D n g x) (w:=0)
      fun n hn => by simp [h.vanishes n (hn.trans_lt hi)]
    simp only [V,he]
    simp [oscillation,block]
  have hh (i) : V i + C * mass (D (τ.t i) g) ≤ 9 * C * mass g := by
    induction i with
    | zero =>
      have h₀ : V 0 = 0 := by simp [V,oscillation]
      rw [h₀,zero_add]
      have h₉ : C ≤ 9*C := le_mul_of_one_le_left (by positivity) (by norm_num)
      exact mul_le_mul' h₉ (h.contraction _ _ hg)
    | succ i ih =>
      have he : V (i+1) = V i + ∑' x, block (τ.t i) (τ.t (i+1)) (fun n => D n g x) := by
        simp only [V,oscillation,sum_range_succ,ENNReal.tsum_add]
      rw [he,add_assoc]
      by_cases hi : N ≤ τ.t i
      · apply le_trans _ ih
        apply add_le_add_right
        apply le_trans (add_le_add_left (h.block_le hc hg hi) _)
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (h.shell _ _ hi
          (τ.strict.monotone (Nat.le_succ _)) g hg) (by positivity)
      · rw [hz i (lt_of_not_ge hi),zero_add]
        apply le_trans (add_le_add (h.crossing_le hc hg _ _)
          (mul_le_mul_of_nonneg_left (h.contraction _ _ hg) (by positivity)))
        exact le_of_eq (by ring)
  exact le_self_add.trans (hh m)

def reverseScale (D : ℕ → (G → ℂ) → G → ℂ) (N T : ℕ) (g : G → ℂ) (m : ℕ) :=
  if m = 0 then 0 else D (max N (T-m)) g

theorem small_scales (h : Projections D N) {g : G → ℂ} (hg : HasFiniteSupport g) (T : ℕ) :
    (∑' x, ⨆ n : ℕ, ⨆ _ : N ≤ n ∧ n < T, ‖D n g x‖ₑ^2) ≤
      ((Nat.clog 2 (T-N)+1:ℕ) : ℝ≥0∞)^2 * mass g := by
  let P := reverseScale D N T g
  have hz : P 0 = 0 := by simp [P,reverseScale]
  have hc (n) : mass (P n) ≤ mass g := by
    by_cases hn : n = 0
    · simp [hn,hz,mass]
    · simpa [P,reverseScale,hn] using h.contraction (max N (T-n)) _ hg
  have hd (m n) (hmn : m ≤ n) : mass (P n - P m) + mass (P m) ≤ mass (P n) := by
    by_cases hm : m = 0
    · simp [hm,hz,mass]
    · have hn : n ≠ 0 := by omega
      simp only [P,reverseScale,if_neg hm,if_neg hn]
      exact h.shell _ _ (le_max_left _ _) (by omega) g hg
  apply le_trans _ (rademacher_menshov P hz hc hd _)
  refine ENNReal.tsum_le_tsum fun x => iSup₂_le fun n hn => ?_
  have ht : T - n ≤ 2 ^ Nat.clog 2 (T-N) :=
    le_trans (by omega : T-n ≤ T-N) (Nat.le_pow_clog (by norm_num) _)
  have he : P (T-n) = D n g := by
    simp [P,reverseScale,show T-n ≠ 0 by omega,show max N (T-(T-n)) = n by omega]
  exact le_iSup₂_of_le (T-n) ht (by rw [he])

end FunctionFieldBourgain
