import FunctionFieldBourgain.ECJac

/-! # Kuo–Liu–Zhao Lemma 4.3 for a one-variable system
In the application the other coordinate in dimension two is free.
We use the actual one-dimensional saving, with no loss in the two partitions. -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Polynomial Finset
open scoped Classical
variable {I J F : Type*} [Fintype I] [Fintype J] [Field F]
    {w : F[X]} {d : I → ℕ} {a b k l p : ℕ}

theorem signed_scale (x σ : I → F[X]) (w : F[X]) (a i : ℕ) :
    signedSum σ (fun j => w^a * x j) i = w^(i*a)*signedSum σ x i := by
  rw [signedSum,signedSum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_pow,← pow_mul,Nat.mul_comm]
  ring

variable [Fact p.Prime] [CharP F p]

theorem undo_shift (hc : extendedClosed p d) (hw : w ≠ 0)
    (hl : ∀ i, d i * a ≤ l) (σ : I → ℤ) (x y : I → F[X]) (c : F[X])
    (h : ∀ i, w^l ∣ signedSum (signs F σ) (fun j => w^a * x j + c) (d i) -
      signedSum (signs F σ) (fun j => w^a * y j + c) (d i)) :
    ∀ i, w^(l-d i*a) ∣ signedSum (signs F σ) x (d i) - signedSum (signs F σ) y (d i) := by
  intro i
  have ht := translate hc σ _ _ _ (-c) h i
  simp only [add_neg_cancel_right,signed_scale,← mul_sub] at ht
  apply (mul_dvd_mul_iff_left (pow_ne_zero (d i*a) hw)).mp
  rwa [← pow_add,Nat.add_sub_of_le (hl i)]

omit [Fact p.Prime] [CharP F p] in
theorem partition_exponents (hd : ∀ i, 0 < d i) (hk : ∀ i, d i ≤ k) (hab : a ≤ b) :
    (∑ i, (k*b-a-(k*b-d i*a))) + (∑ i, (k*b-d i*b)) =
      (Fintype.card I*k-∑ i, d i)*b + ((∑ i, d i)-Fintype.card I)*a := by
  have hx (i) : k*b-a-(k*b-d i*a) = d i*a-a := by
    have hi := Nat.mul_le_mul (hk i) hab
    have hj := Nat.le_mul_of_pos_left a (hd i)
    omega
  simp_rw [hx]
  rw [sum_tsub_distrib _ (fun i _ => Nat.le_mul_of_pos_left a (hd i)),
    sum_tsub_distrib _ (fun i _ => Nat.mul_le_mul_right b (hk i)),
    ← sum_mul,← sum_mul,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul,
    Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib,Nat.mul_assoc,add_comm,← sum_mul]

variable [Fintype F]

/-- The coordinates x are the scaled variables h in KLZ (p. 861), and
c = ξ − η. Solutions are counted as distinct classes modulo w^(kb−a). -/
theorem lemma_4_3 (hw : Irreducible w) (hab : a < b) (hk : 0 < k)
    (hd : ∀ i, 0 < d i) (hk' : ∀ i, d i ≤ k) (hc : extendedClosed p d)
    (σ : I → ℤ) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (x : J → I → F[X]) (c : F[X]) (m : I → F[X])
    (hx : ∀ u v, (∀ i, w^(k*b-a) ∣ x u i - x v i) → u = v)
    (hz : ∀ u i, w^(d i*b) ∣ signedSum (signs F σ)
      (fun j => w^a * x u j + c) (d i) - m i)
    (hr : ∀ u, (powerJac w d (x u)).det ≠ 0) :
    Fintype.card J ≤ (∏ i, d i) * ((Fintype.card F)^w.natDegree)^
      ((Fintype.card I*k-∑ i, d i)*b + ((∑ i, d i)-Fintype.card I)*a) := by
  let Y (u : J) (i : I) := signedSum (signs F σ) (fun j => w^a * x u j + c) (d i)
  have hY (u v i) : w^(d i*b) ∣ Y u i - Y v i := by
    unfold Y
    simpa using dvd_sub (hz u i) (hz v i)
  rw [← partition_exponents hd hk' hab.le,pow_add,← mul_assoc]
  refine refine_system hw.ne_zero (fun i => d i*b)
    (fun i => Nat.mul_le_mul_right b (hk' i)) Y hY ?_
  intro S hS
  rw [← Fintype.card_coe]
  have hl : 0 < k*b-a := Nat.sub_pos_of_lt (hab.trans_le (Nat.le_mul_of_pos_left b hk))
  refine mixed_bound hw hl (signedSystem (signs F σ) d) d hd (signed_degree _ _)
    (fun i => k*b-d i*a) (fun i => Nat.sub_le_sub_left (Nat.le_mul_of_pos_left a (hd i)) _)
    (fun u : S => x u) (fun u v he => Subtype.ext (hx u v he)) ?_
    (fun u => jac_regular hw d _ hs (hr u))
  intro u v i
  rw [signed_eval,signed_eval]
  exact undo_shift hc hw.ne_zero (fun j => Nat.mul_le_mul (hk' j) hab.le)
    σ (x u) (x v) c (hS u u.2 v v.2) i

end FunctionFieldBourgain.EC
