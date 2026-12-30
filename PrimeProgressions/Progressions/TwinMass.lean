import Progressions.Statements

/-! Weighted counts on (N, 2N] imply a lower bound in every sufficiently
large initial segment. The prime surplus is signed before summation. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace Progressions.Twins

def primeHits (H : Finset ℕ) (n : ℕ) :=
  (H.filter fun h => (n+h).Prime).card

def roughAt (H : Finset ℕ) (ε : ℝ) (n : ℕ) :=
  Rough (∏ h ∈ H, (n+h)) ((n:ℝ)^ε)

def dyadic (N : ℕ) := Icc (N+1) (2*N)

def discarded (H : Finset ℕ) (ε : ℝ) (N : ℕ) :=
  (dyadic N).filter fun n => ¬ roughAt H ε n

def surplus (H : Finset ℕ) (m : ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  ((primeHits H n : ℝ) - m) * w n

variable {H : Finset ℕ} {m N X : ℕ} {ε c C : ℝ} {w : ℕ → ℝ}

structure BlockMass (H : Finset ℕ) (m : ℕ) (ε c C : ℝ) (N : ℕ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ n ∈ dyadic N, 0 ≤ w n
  gain : c * N / Real.log N ^ H.card ≤ ∑ n ∈ dyadic N, surplus H m w n
  loss : ∑ n ∈ discarded H ε N, w n ≤
    (c / (2 * ((H.card:ℝ)+1))) * N / Real.log N ^ H.card
  cap : ∀ n ∈ dyadic N, roughAt H ε n → w n ≤ C

lemma BlockMass.pointwise (h : BlockMass H m ε c C N w) (hC : 0 ≤ C) (hx : 2*N ≤ X)
    {n : ℕ} (hn : n ∈ dyadic N) :
    surplus H m w n ≤
      (if n ∈ ambient H m ε X then ((H.card:ℝ)+1)*C else 0) +
      ((H.card:ℝ)+1) * (if ¬ roughAt H ε n then w n else 0) := by
  have hn' := h.nonneg n hn
  have hh : (primeHits H n : ℝ) ≤ H.card := Nat.cast_le.mpr (card_filter_le _ _)
  have hk : (primeHits H n : ℝ) - m ≤ (H.card:ℝ)+1 := by linarith
  have hu := mul_le_mul_of_nonneg_right hk hn'
  by_cases hr : roughAt H ε n
  · rw [if_neg (not_not.mpr hr),mul_zero,add_zero]
    by_cases hm : m+1 ≤ primeHits H n
    · obtain ⟨hl,ht⟩ := mem_Icc.mp hn
      have ha : n ∈ ambient H m ε X :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,ht.trans hx⟩,hr,hm⟩
      rw [if_pos ha]
      exact hu.trans (mul_le_mul_of_nonneg_left (h.cap n hn hr) (by positivity))
    have hle : (primeHits H n : ℝ) ≤ m := Nat.cast_le.mpr (by omega)
    refine (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hn').trans ?_
    split <;> positivity
  rw [if_pos hr]
  exact hu.trans (le_add_of_nonneg_left (by split <;> positivity))


theorem BlockMass.lower (h : BlockMass H m ε c C N w) (hC : 0 ≤ C) (hx : 2*N ≤ X) :
    c * N / Real.log N ^ H.card ≤
      2 * (((H.card:ℝ)+1)*C) * (ambient H m ε X).card := by
  have hs := h.gain.trans (sum_le_sum (fun _ hn => h.pointwise hC hx hn))
  rw [sum_add_distrib,← mul_sum,← sum_filter,← sum_filter,sum_const,nsmul_eq_mul] at hs
  have hi : ((dyadic N).filter fun n => n ∈ ambient H m ε X) ⊆ ambient H m ε X :=
    fun _ hn => (mem_filter.mp hn).2
  have ht := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hi))
    (by positivity : 0 ≤ ((H.card:ℝ)+1)*C)
  have hh := hs.trans (add_le_add ht (mul_le_mul_of_nonneg_left h.loss (by positivity)))
  have he : ((H.card:ℝ)+1) * (c / (2 * ((H.card:ℝ)+1)) * N / Real.log N ^ H.card) =
      c * N / Real.log N ^ H.card / 2 := by
    rw [← mul_div_assoc,← mul_assoc]
    have hz : ((H.card:ℝ)+1) * (c / (2 * ((H.card:ℝ)+1))) = c/2 := by
      field_simp
    rw [hz]
    ring
  rw [he] at hh
  linarith


lemma BlockMass.initial_segment (h : BlockMass H m ε c C N w) (hc : 0 < c) (hC : 0 < C)
    (hn : 2 ≤ N) (hx : 2*N ≤ X) (hx' : X ≤ 3*N) :
    c / (6 * (((H.card:ℝ)+1)*C)) * X / Real.log X ^ H.card ≤
      ((ambient H m ε X).card:ℝ) := by
  have hh := h.lower hC.le hx
  have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_pos hn'
  have hle : Real.log N ≤ Real.log X :=
    Real.log_le_log (by linarith) (Nat.cast_le.mpr (by omega))
  let K := ((H.card:ℝ)+1)*C
  have hk : 0 < K := by unfold K; positivity
  calc
    _ ≤ c / (6*K) * (3*N) / Real.log N ^ H.card := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ hlog.le hle _)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hx' : (X:ℝ) ≤ 3*N)
        (by positivity : 0 ≤ c / (6*K))
    _ = (c * N / Real.log N ^ H.card) / (2*K) := by field_simp; norm_num
    _ ≤ _ := (div_le_iff₀ (by positivity : 0 < 2*K)).mpr (hh.trans_eq (mul_comm _ _))

/-- A positive surplus after controlling non-rough translates suffices
for the counting hypothesis in the generalized twin theorem. -/
theorem count_of_block_mass (hc : 0 < c) (hC : 0 < C)
    (h : ∀ᶠ N : ℕ in atTop, ∃ w : ℕ → ℝ, BlockMass H m ε c C N w) :
    Count H m ε := by
  refine ⟨c / (6 * (((H.card:ℝ)+1)*C)),by positivity,?_⟩
  obtain ⟨N₀,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (2*N₀+4)] with X hX
  obtain ⟨w,hw⟩ := hN (X/2) (by omega)
  exact hw.initial_segment hc hC (by omega) (by omega) (by omega)

theorem count_of_weights (w : ℕ → ℕ → ℝ) (hc : 0 < c) (hC : 0 < C)
    (hn : ∀ᶠ N : ℕ in atTop, ∀ n ∈ dyadic N, 0 ≤ w N n)
    (hg : ∀ᶠ N : ℕ in atTop, c * N / Real.log N ^ H.card ≤
      ∑ n ∈ dyadic N, ((primeHits H n:ℝ) - m) * w N n)
    (hl : ∀ᶠ N : ℕ in atTop, ∑ n ∈ discarded H ε N, w N n ≤
      (c / (2 * ((H.card:ℝ)+1))) * N / Real.log N ^ H.card)
    (hb : ∀ᶠ N : ℕ in atTop, ∀ n ∈ dyadic N, roughAt H ε n → w N n ≤ C) :
    Count H m ε := by
  apply count_of_block_mass hc hC
  filter_upwards [hn,hg,hl,hb] with N h₁ h₂ h₃ h₄
  exact ⟨w N,h₁,h₂,h₃,h₄⟩


/-- The classes may vary with N. A surplus normalized by their number
adds back to the full surplus, and at most one class contributes at n. -/
theorem BlockMass.of_residues {W : ℕ} {s : Finset ℕ} {f : ℕ → ℕ → ℝ}
    (hs : s.Nonempty) (hC : 0 < C)
    (hm : ∀ b ∈ s, BlockMass H m ε (c / s.card) C N (f b))
    (hf : ∀ b ∈ s, ∀ n ∈ dyadic N, n % W ≠ b → f b n = 0) :
    BlockMass H m ε c C N (fun n => ∑ b ∈ s, f b n) := by
  have hc : (s.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  constructor
  · intro n hn
    exact sum_nonneg (fun b hb => (hm b hb).nonneg n hn)
  · unfold surplus
    simp_rw [mul_sum]
    rw [sum_comm]
    apply le_trans _ (sum_le_sum (fun b hb => (hm b hb).gain))
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,← mul_assoc,mul_div_cancel₀ _ hc]
  · rw [sum_comm]
    apply (sum_le_sum (fun b hb => (hm b hb).loss)).trans
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,← mul_assoc,← mul_div_assoc,mul_div_cancel₀ _ hc]
  · intro n hn hr
    by_cases bh : n % W ∈ s
    · rw [sum_eq_single_of_mem _ bh (fun b hb he => hf b hb n hn he.symm)]
      exact (hm _ bh).cap n hn hr
    rw [sum_eq_zero (fun b hb => hf b hb n hn (fun he => bh (he.symm ▸ hb)))]
    exact hC.le

theorem count_of_residue_mass (hc : 0 < c) (hC : 0 < C)
    (h : ∀ᶠ N : ℕ in atTop, ∃ (W : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℝ),
      s.Nonempty ∧ (∀ b ∈ s, BlockMass H m ε (c / s.card) C N (f b)) ∧
      (∀ b ∈ s, ∀ n ∈ dyadic N, n % W ≠ b → f b n = 0)) :
    Count H m ε := by
  apply count_of_block_mass hc hC
  filter_upwards [h] with N hN
  obtain ⟨W,s,f,hs,hm,hf⟩ := hN
  exact ⟨_,BlockMass.of_residues hs hC hm hf⟩

end Progressions.Twins
