import TwoSquares.GaussSign
import TwoSquares.Dyadic

/-! Valuation shells for the complete sum, §4. Each contribution below
counts the exact set p^j ∣ v and p^(j+1) ∤ v by subtracting two nested sums. -/
noncomputable section
namespace TwoSquares.Local
open Finset

def layer (p s a j : ℕ) : ℂ :=
  ∑ v ∈ range (p^s), if p^j ∣ v then G (p^s) (a*v^2)^2 else 0

theorem count_multiples {p s j : ℕ} (hp : 0 < p) (hj : j ≤ s) :
    (∑ v ∈ range (p^s), if p^j ∣ v then (1:ℂ) else 0) = (p:ℂ)^(s-j) := by
  conv_lhs => rw [show p^s = p^j * p^(s-j) from by rw [← pow_add, Nat.add_sub_of_le hj]]
  simpa using (sum_multiple (pow_pos hp j) (p^(s-j)) (fun _ => 1))

theorem layer_sub {p s a j : ℕ} (hp : p.Prime) (hj : 2*j < s) :
    layer p s a j - layer p s a (j+1) =
      ((p:ℂ)^(s-j) - p^(s-(j+1))) * ((p:ℂ)^(2*j) * G (p^(s-2*j)) a)^2 := by
  rw [← count_multiples hp.pos (show j ≤ s by omega),
    ← count_multiples hp.pos (show j+1 ≤ s by omega)]
  unfold layer
  rw [← sum_sub_distrib, ← sum_sub_distrib, sum_mul]
  apply sum_congr rfl
  intro v _
  by_cases h : p^(j+1) ∣ v
  · have hd := dvd_trans (pow_dvd_pow p (Nat.le_succ j)) h
    simp [h, hd]
  by_cases hd : p^j ∣ v
  · rw [if_neg h, if_neg h, if_pos hd, if_pos hd, sub_zero, sub_zero, one_mul]
    obtain ⟨u,rfl⟩ := hd
    have hu : ¬p ∣ u := by
      intro e
      exact h (by rw [pow_succ]; exact Nat.mul_dvd_mul_left _ e)
    have hu' : u.Coprime (p^(s-2*j)) := hp.coprime_pow_of_not_dvd hu
    have : NeZero (p^(s-2*j)) := ⟨(pow_pos hp.pos _).ne'⟩
    have he : G (p^s) (a*(p^j*u)^2) = (p:ℂ)^(2*j) * G (p^(s-2*j)) a := by
      rw [show a*(p^j*u)^2 = p^(2*j)*(a*u^2) by rw [mul_comm 2, pow_mul]; ring]
      have hq := G_scale (pow_pos hp.pos (s-2*j)) (pow_pos hp.pos (2*j)) (a*u^2)
      rw [← pow_add, Nat.add_sub_of_le hj.le, G_unit_square _ _ hu', Nat.cast_pow] at hq
      exact hq
    rw [he]
  · simp [h, hd]

theorem layer_last {p s a : ℕ} (hp : p.Prime) (r : ℕ) (hr : r ≤ s) (hs : s ≤ 2*r) :
    layer p s a r = (p:ℂ)^(s-r) * ((p:ℂ)^s)^2 := by
  rw [← count_multiples hp.pos hr, sum_mul]
  apply sum_congr rfl
  intro v _
  by_cases h : p^r ∣ v
  · rw [if_pos h, if_pos h, one_mul]
    have hd : p^s ∣ a*v^2 := dvd_mul_of_dvd_right
      ((pow_dvd_pow p hs).trans (by rw [mul_comm 2, pow_mul]; exact pow_dvd_pow_of_dvd h 2)) _
    obtain ⟨b,hb⟩ := hd
    rw [hb, G]
    simp only [mul_assoc, ψ_multiple (pow_pos hp.pos s), sum_const, card_range, nsmul_eq_mul,
      mul_one, Nat.cast_pow]
  · simp [h]

theorem T_shells {p s a : ℕ} (hp : p.Prime) (r : ℕ) (hr : r = (s+1)/2) :
    T (p^s) a = (p:ℂ)^(s-r) * ((p:ℂ)^s)^2 +
      ∑ j ∈ range r, ((p:ℂ)^(s-j) - p^(s-(j+1))) *
        ((p:ℂ)^(2*j) * G (p^(s-2*j)) a)^2 := by
  rw [← layer_last (a:=a) hp r (by omega) (by omega)]
  rw [sum_congr rfl (g := fun j => layer p s a j - layer p s a (j+1))
    (fun j hj => (layer_sub hp (by have := mem_range.mp hj; omega)).symm)]
  rw [sum_range_sub', add_sub_cancel]
  simp [layer,T]

end TwoSquares.Local
