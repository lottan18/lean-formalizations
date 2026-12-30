import GroupIntersective.Content

/-! Section 6. The exponent at which the derivative ceases to be
identically zero, and the bound for the product in equation (7.1). -/
noncomputable section
open Polynomial Finset
open scoped Nat
namespace GroupIntersective

open Classical in
def gamma (f : ℤ[X]) (p : ℕ) : ℕ :=
  if hx : ∃ e, ¬ zeroMod (p^e) (derivative f) then Nat.find hx else 1

theorem gamma_pos (f : ℤ[X]) (p : ℕ) : 0 < gamma f p := by
  classical
  unfold gamma
  split
  · rename_i he
    apply Nat.pos_of_ne_zero
    intro h0
    have hn := Nat.find_spec he
    rw [h0,pow_zero] at hn
    exact hn (by simp [zeroMod])
  · exact one_pos

theorem gamma_min {f : ℤ[X]} {e p : ℕ} (he : e < gamma f p) :
    zeroMod (p^e) (derivative f) := by
  classical
  by_contra hn
  have hx : ∃ j, ¬ zeroMod (p^j) (derivative f) := ⟨e,hn⟩
  rw [gamma,dif_pos hx] at he
  exact Nat.find_min hx he hn

theorem gamma_spec {f : ℤ[X]} (hd : 2 ≤ f.natDegree) {p : ℕ} (hp : p.Prime) :
    ¬ zeroMod (p^gamma f p) (derivative f) := by
  classical
  have hder : derivative f ≠ 0 := by
    intro he
    have ht := natDegree_derivative f
    rw [he,natDegree_zero] at ht
    omega
  have hex : ∃ x : ℤ, (derivative f).eval x ≠ 0 := by
    by_contra! hz
    exact hder (eq_zero_of_vanish le_rfl fun i _ => hz i)
  obtain ⟨x,hx⟩ := hex
  let n := ((derivative f).eval x).natAbs
  have hlt : n < p^n := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le n)
  have he : ∃ j, ¬ zeroMod (p^j) (derivative f) := by
    refine ⟨n,?_⟩
    intro hz
    have hdiv := Int.natAbs_dvd_natAbs.mpr (hz x)
    rw [Int.natAbs_natCast] at hdiv
    exact hlt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hdiv)
  rw [gamma,dif_pos he]
  exact Nat.find_spec he

theorem prod_prime_pow_dvd {s : Finset ℕ} {v : ℕ → ℕ} {M : ℕ}
    (hs : ∀ p ∈ s, p.Prime) (hv : ∀ p ∈ s, p ^ v p ∣ M) :
    ∏ p ∈ s, p^v p ∣ M := by
  rw [← Int.natCast_dvd_natCast,Nat.cast_prod]
  apply prod_dvd_of_coprime
  · intro p hp q hq hpq
    exact (Nat.coprime_pow_primes _ _ (hs p hp) (hs q hq) hpq).isCoprime
  · exact fun p hp => Int.natCast_dvd_natCast.mpr (hv p hp)

theorem content_pos {f : ℤ[X]} (hf : 0 < f.natDegree) :
    0 < linearContent f f.natDegree := by
  have hn : f ≠ 0 := fun he => by simp [he] at hf
  apply Nat.pos_of_ne_zero
  intro hz
  have hd := content_dvd_coeff f le_rfl hf
  rw [hz,Nat.cast_zero,zero_dvd_iff] at hd
  exact (leadingCoeff_ne_zero.mpr hn) hd

theorem gamma_product (f : ℤ[X]) (hd : 0 < f.natDegree)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p ^ (gamma f p - 1)) ≤
      (f.natDegree - 1)! * (f.natDegree ! * linearContent f f.natDegree) := by
  have hx := content_pos hd
  apply Nat.le_of_dvd (by positivity)
  apply prod_prime_pow_dvd hs
  intro p _
  have hz : zeroMod (p^(gamma f p - 1)) (derivative f) :=
    gamma_min (Nat.sub_lt (gamma_pos f p) one_pos)
  exact (lemma_6_3_derivative le_rfl hz).trans
    (mul_dvd_mul_left _ (derivativeContent_dvd _ _))

theorem equation_7_1 {h : ℤ[X]} (hi : IsIntersective h) (hd : 2 ≤ h.natDegree) :
    ∃ B : ℕ, 0 < B ∧ ∀ ℓ : ℕ, 0 < ℓ → ∀ s : Finset ℕ,
      (∀ p ∈ s, p.Prime) → ∏ p ∈ s, p ^ (gamma (auxiliary hi ℓ) p - 1) ≤ B := by
  obtain ⟨D,hD,hc⟩ := lemma_6_2 hi
  refine ⟨(h.natDegree - 1)! * (h.natDegree ! * D),by positivity,?_⟩
  intro ℓ hℓ s hs
  have hh := auxiliary_degree hi hℓ
  apply (gamma_product _ (by rw [hh]; omega) hs).trans
  rw [hh]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hc ℓ hℓ))

end GroupIntersective
