import Progressions.TwinMass
import Progressions.TwinResidues

open Finset Filter
noncomputable section
namespace Progressions.Twins

abbrev L (k W N : ℕ) : ℝ := (((W.totient:ℝ) / W) * Real.log N)^k
abbrev massScale (k W N : ℕ) : ℝ := (N:ℝ) / W * L k W N

variable {k W N m b : ℕ} {ε c C a : ℝ} {H : Finset ℕ}

theorem L_pos (k : ℕ) (hW : 0 < W) (hN : 1 < N) : 0 < L k W N := by
  have ht : 0 < W.totient := Nat.totient_pos.mpr hW
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  unfold L
  positivity

theorem massScale_pos (k : ℕ) (hW : 0 < W) (hN : 1 < N) : 0 < massScale k W N :=
  mul_pos (by positivity) (L_pos k hW hN)

private def adjustClass (k W N : ℕ) (a : ℝ) (H : Finset ℕ) :=
  a * W / (((allowed H W).card:ℝ) * Real.log N ^ k * L k W N)

private theorem adjustClass_eq (hW : 0 < W) (hN : 1 < N) :
    adjustClass k W N a H * massScale k W N =
      a / (allowed H W).card * N / Real.log N ^ k := by
  have hL := L_pos k hW hN
  have hw : 0 < (W:ℝ) := by positivity
  rw [adjustClass,massScale]
  simp only [div_eq_mul_inv,mul_inv]
  generalize ((allowed H W).card:ℝ) = S
  field_simp

private theorem adjustClass_cap (hW : 0 < W) (hN : 1 < N)
    (hs : 0 < (allowed H W).card)
    (ha : a * W * ((W.totient:ℝ) / W)^k ≤ ((allowed H W).card:ℝ)) :
    adjustClass k W N a H * (L k W N)^2 ≤ 1 := by
  have hL := L_pos k hW hN
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  rw [adjustClass,div_mul_eq_mul_div,div_le_one (by positivity),pow_two,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hL.le
  rw [L,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ha (by positivity)

private def restrictClass (W : ℕ) (u : ℝ) (f : ℕ → ℝ) (b n : ℕ) : ℝ :=
  if n % W = b then u * f n else 0

private theorem sum_restrictClass (S : Finset ℕ) (u : ℝ) (f : ℕ → ℝ) (b W : ℕ) :
    ∑ n ∈ S, restrictClass W u f b n = u * ∑ n ∈ S with n % W = b, f n := by
  rw [mul_sum,sum_filter]
  rfl

private theorem surplus_restrictClass (S : Finset ℕ) (u : ℝ) (f : ℕ → ℝ) (b W : ℕ) :
    ∑ n ∈ S, surplus H m (restrictClass W u f b) n =
      u * ∑ n ∈ S with n % W = b, surplus H m f n := by
  rw [mul_sum,sum_filter]
  apply sum_congr rfl
  intro n _
  unfold surplus restrictClass
  split
  · ring
  · simp


private theorem normalizeBlock {f : ℕ → ℝ}
    (hW : 0 < W) (hN : 1 < N) (hcard : H.card = k)
    (hs : 0 < (allowed H W).card) (ha : 0 < a) (hC : 0 < C)
    (hA : a * W * ((W.totient:ℝ) / W)^k ≤ ((allowed H W).card:ℝ))
    (hn : ∀ n ∈ Ioc N (2*N), 0 ≤ f n)
    (hb : ∀ n ∈ Ioc N (2*N), roughAt H ε n → f n ≤ C * (L k W N)^2)
    (hg : c * massScale k W N ≤
      ∑ n ∈ Ioc N (2*N) with n % W = b, surplus H m f n)
    (hl : (∑ n ∈ discarded H ε N with n % W = b, f n) ≤
      (c / (2*((k:ℝ)+1))) * massScale k W N) :
    BlockMass H m ε (a*c / (allowed H W).card) C N
      (restrictClass W (adjustClass k W N a H) f b) := by
  have he : dyadic N = Ioc N (2*N) := by
    ext n
    simp only [dyadic,mem_Icc,mem_Ioc]
    omega
  let u := adjustClass k W N a H
  have hu : 0 ≤ u := by
    have hL := L_pos k hW hN
    have ht : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    unfold u adjustClass
    positivity
  have hu' : u * massScale k W N = a / (allowed H W).card * N / Real.log N ^ k :=
    adjustClass_eq hW hN
  constructor
  · rw [he]
    intro n h
    exact ite_nonneg (mul_nonneg hu (hn n h)) le_rfl
  · rw [he,hcard,surplus_restrictClass]
    apply le_trans _ (mul_le_mul_of_nonneg_left hg hu)
    rw [mul_left_comm u,hu']
    exact le_of_eq (by ring)
  · rw [hcard,sum_restrictClass]
    apply (mul_le_mul_of_nonneg_left hl hu).trans
    rw [mul_left_comm u,hu']
    exact le_of_eq (by ring)
  · rw [he]
    intro n h hr
    unfold restrictClass
    split
    · apply (mul_le_mul_of_nonneg_left (hb n h hr) hu).trans
      rw [mul_left_comm u]
      exact mul_le_of_le_one_right hC.le (adjustClass_cap hW hN hs hA)
    exact hC.le

theorem count_of_normalized (h : Fin k → ℕ) (hh : Function.Injective h)
    (ha : Admissible (univ.image h)) (w : ℕ → ℕ) (f : ℕ → ℕ → ℝ)
    (hc : 0 < c) (hC : 0 < C)
    (hn : ∀ᶠ N : ℕ in atTop, let W := primorial (w N)
      (∀ n ∈ Ioc N (2*N), 0 ≤ f N n) ∧
      (∀ n ∈ Ioc N (2*N), roughAt (univ.image h) ε n → f N n ≤ C * (L k W N)^2) ∧
      ∀ b ∈ allowed (univ.image h) W,
        (c * massScale k W N ≤ ∑ n ∈ Ioc N (2*N) with n % W = b,
          surplus (univ.image h) m (f N) n) ∧
        (∑ n ∈ discarded (univ.image h) ε N with n % W = b, f N n) ≤
          (c / (2*((k:ℝ)+1))) * massScale k W N) :
    Count (univ.image h) m ε := by
  obtain ⟨a,ha',hA⟩ := residue_count_lower ha
  have hcard : (univ.image h).card = k := by
    rw [card_image_of_injective _ hh,card_univ,Fintype.card_fin]
  apply count_of_residue_mass (mul_pos ha' hc) hC
  filter_upwards [hn,eventually_gt_atTop 1] with N hn hN
  obtain ⟨hf,hb,hm⟩ := hn
  let W := primorial (w N)
  have hW : 0 < W := primorial_pos _
  have ht : 0 < W.totient := Nat.totient_pos.mpr hW
  have hA' : a * W * ((W.totient:ℝ) / W)^k ≤ ((allowed (univ.image h) W).card:ℝ) := by
    simpa only [hcard] using hA (w N)
  have hs : 0 < (allowed (univ.image h) W).card :=
    Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hA')
  refine ⟨W,allowed (univ.image h) W,
    restrictClass W (adjustClass k W N a (univ.image h)) (f N),
    card_pos.mp hs,?_,?_⟩
  · intro b hmem
    exact normalizeBlock hW hN hcard hs ha' hC hA' hf hb (hm b hmem).1 (hm b hmem).2
  · intro b _ n _ hne
    exact if_neg hne

end Progressions.Twins
