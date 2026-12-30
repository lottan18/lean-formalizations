import TwoSquares.Spacing

/-! # The two difference-of-squares multiplicities in the minor arc argument -/
noncomputable section
namespace TwoSquares.Minor
open Finset

def pairs (s : Finset ℕ) : Finset (ℕ × ℕ) := (s ×ˢ s).filter (fun p ↦ p.2 < p.1)

def diff (p : ℕ × ℕ) : ℕ := p.1^2 - p.2^2

theorem diff_mem {s : Finset ℕ} {K : ℕ} (hk : ∀ x ∈ s, x ≤ K) (p : ℕ × ℕ)
    (hp : p ∈ pairs s) : diff p ∈ Icc 1 (K^2) := by
  obtain ⟨hm, hx⟩ := mem_filter.mp hp
  have hlt := Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0)
  have hle := Nat.pow_le_pow_left (hk _ (mem_product.mp hm).1) 2
  rw [diff, mem_Icc]
  omega

theorem fiber_bound (s : Finset ℕ) {n : ℕ} (hn : 0 < n) :
    #((pairs s).filter (fun p ↦ diff p = n)) ≤ n.divisors.card := by
  refine card_le_card_of_injOn (fun p ↦ p.1-p.2) ?_ ?_
  · intro p hp
    have he := (mem_filter.mp hp).2
    rw [diff, Nat.sq_sub_sq] at he
    exact Nat.mem_divisors.mpr ⟨⟨p.1+p.2, by rw [← he, Nat.mul_comm]⟩, hn.ne'⟩
  · intro p hp q hq he
    obtain ⟨hp', hpn⟩ := mem_filter.mp hp
    obtain ⟨hq', hqn⟩ := mem_filter.mp hq
    have hplt := (mem_filter.mp hp').2
    have hqlt := (mem_filter.mp hq').2
    rw [diff, Nat.sq_sub_sq] at hpn hqn
    change p.1 - p.2 = q.1 - q.2 at he
    rw [he] at hpn
    have hh := Nat.mul_right_cancel (Nat.sub_pos_of_lt hqlt) (hpn.trans hqn.symm)
    exact Prod.ext (by omega) (by omega)

def divisorLoss (K : ℕ) (δ : ℝ) : ℝ :=
  Nat.divisorRpowBoundConst δ * ((K : ℝ)^2)^δ

theorem divisorLoss_nonneg (K : ℕ) {δ : ℝ} (hd : 0 < δ) : 0 ≤ divisorLoss K δ :=
  mul_nonneg (Nat.divisorRpowBoundConst_pos hd).le (by positivity)

theorem pair_bound {s : Finset ℕ} {K : ℕ} (hk : ∀ x ∈ s, x ≤ K) {g : ℕ → ℝ}
    (hg : ∀ n, 0 ≤ g n) {δ : ℝ} (hd : 0 < δ) :
    ∑ p ∈ pairs s, g (diff p) ≤ divisorLoss K δ * ∑ n ∈ Icc 1 (K^2), g n := by
  rw [← sum_fiberwise_of_maps_to' (diff_mem hk), mul_sum]
  refine sum_le_sum fun n hn ↦ ?_
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hg _)
  obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
  apply (Nat.cast_le.mpr (fiber_bound s hn₁)).trans
  apply (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hd n).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast hn₂) hd.le) (Nat.divisorRpowBoundConst_pos hd).le

theorem double_sum_bound {s : Finset ℕ} {K : ℕ} (hk : ∀ x ∈ s, x ≤ K)
    {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) {L : ℝ}
    (diag : ∀ x ∈ s, f x x ≤ L)
    (off : ∀ x ∈ s, ∀ y ∈ s, y < x → f x y ≤ g (x^2-y^2) ∧ f y x ≤ g (x^2-y^2))
    {δ : ℝ} (hd : 0 < δ) :
    ∑ x ∈ s, ∑ y ∈ s, f x y ≤
      s.card * L + 2 * divisorLoss K δ * ∑ n ∈ Icc 1 (K^2), g n := by
  let G (x y : ℕ) := if y < x then g (x^2-y^2) else 0
  have hs : ∑ x ∈ s, ∑ y ∈ s, G x y ≤ divisorLoss K δ * ∑ n ∈ Icc 1 (K^2), g n := by
    have h := pair_bound hk hg hd
    rw [pairs, sum_filter, sum_product] at h
    exact h
  have hs' : ∑ x ∈ s, ∑ y ∈ s, G y x ≤ divisorLoss K δ * ∑ n ∈ Icc 1 (K^2), g n := by
    rw [sum_comm]
    exact hs
  have hdiag : ∑ x ∈ s, ∑ y ∈ s, (if y = x then L else 0) = (s.card : ℝ)*L := by
    rw [sum_congr rfl (fun x hx ↦ by
      simp [hx] : ∀ x ∈ s, ∑ y ∈ s, (if y = x then L else 0) = L)]
    simp
  have hm : ∑ x ∈ s, ∑ y ∈ s, f x y ≤
      ∑ x ∈ s, ∑ y ∈ s, ((if y = x then L else 0) + G x y + G y x) := by
    refine sum_le_sum fun x hx ↦ sum_le_sum fun y hy ↦ ?_
    rcases lt_trichotomy y x with h|h|h
    · simpa [G, h, h.ne, h.not_gt] using (off x hx y hy h).1
    · subst y
      simpa [G] using diag x hx
    · simpa [G, h, h.ne', h.not_gt] using (off y hy x hx h).2
  simp only [sum_add_distrib] at hm
  linarith

end TwoSquares.Minor
