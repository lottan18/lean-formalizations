import GroupIntersective.RicePrimitive

/-! # Linearization for the complete sum

If f' has p-content p^t, all nonconstant coefficients of f are
divisible by p^(t-v_p(k!)). The product of these factorial losses
over distinct primes is at most k!. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace GroupIntersective.Rice
variable {p t n k : ℕ} {f g : ℤ[X]}

abbrev factOrd (p k : ℕ) := k.factorial.factorization p

theorem factOrd_pos (hp : p.Prime) (hle : p ≤ k) : 0 < factOrd p k :=
  hp.factorization_pos_of_dvd (Nat.factorial_pos _).ne' (Nat.dvd_factorial hp.pos hle)

theorem coeff_power (hp : p.Prime) (hf : f.natDegree ≤ k)
    (hd : derivative f = C ((p:ℤ)^t) * g) (i : ℕ) (hi : 0 < i) :
    (p:ℤ)^(t - factOrd p k) ∣ f.coeff i := by
  by_cases hc : f.coeff i = 0
  · rw [hc]; exact dvd_zero _
  have hle := (le_natDegree_of_ne_zero hc).trans hf
  have h0 : (p:ℤ)^t ∣ f.coeff i * i := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [Nat.cast_succ,← coeff_derivative,hd,coeff_C_mul]
    exact dvd_mul_right _ _
  have h1 := h0.trans (mul_dvd_mul_left (f.coeff i)
    (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hi hle)))
  have hc' := (Int.natAbs_pos.mpr hc).ne'
  rw [← Int.natAbs_dvd_natAbs,← Nat.cast_pow,Int.natAbs_natCast,Int.natAbs_mul,
    Int.natAbs_natCast,hp.pow_dvd_iff_le_factorization
      (mul_ne_zero hc' (Nat.factorial_pos k).ne'),Nat.factorization_mul hc' (Nat.factorial_pos k).ne',
    Finsupp.add_apply] at h1
  rw [← Int.natAbs_dvd_natAbs,← Nat.cast_pow,Int.natAbs_natCast,
    hp.pow_dvd_iff_le_factorization hc']
  exact Nat.sub_le_iff_le_add.mpr h1

theorem strip (hp : p.Prime) (hf : f.natDegree ≤ k) (hd : derivative f = C ((p:ℤ)^t) * g) :
    ∃ (u : ℤ[X]) (b : ℤ), f = C b + C ((p:ℤ)^(t - factOrd p k)) * u ∧ u.natDegree ≤ k := by
  have h : C ((p:ℤ)^(t - factOrd p k)) ∣ f - C (f.coeff 0) := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i = 0
    · simp [hi]
    rw [coeff_sub,coeff_C,if_neg hi,sub_zero]
    exact coeff_power hp hf hd _ (Nat.pos_of_ne_zero hi)
  obtain ⟨u,hu⟩ := h
  refine ⟨u,f.coeff 0,by rw [← hu,add_sub_cancel],?_⟩
  rw [← natDegree_C_mul (p:=u) (pow_ne_zero (t - factOrd p k)
    (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)),← hu]
  exact (natDegree_sub_le _ _).trans (max_le hf (by simp))

theorem linearize (f : ℤ[X]) (x d : ℤ) {m : ℕ} (hm : (m:ℤ) ∣ d^2) :
    f.eval (x+d) ≡ f.eval x + (derivative f).eval x * d [ZMOD (m:ℤ)] := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hm
  rw [Int.cast_pow] at hd
  have he (F : ℤ[X]) (a : ℤ) : ((F.eval a:ℤ):ZMod m) = (red m F).eval (a:ZMod m) := by
    rw [red,eval_map]
    exact (eval₂_at_apply (p:=F) (Int.castRingHom (ZMod m)) a).symm
  rw [← ZMod.intCast_eq_intCast_iff,he,Int.cast_add,Int.cast_add,Int.cast_mul,he,he,
    eval_add_of_sq_eq_zero _ _ _ hd,red,derivative_map]

theorem linearize_power (hp : p.Prime) (hf : f.natDegree ≤ k)
    (hd : derivative f = C ((p:ℤ)^t) * g) (x i : ℤ) {j : ℕ}
    (he : n ≤ (t - factOrd p k) + j * 2) :
    f.eval (x+(p:ℤ)^j*i) ≡ f.eval x + (derivative f).eval x * ((p:ℤ)^j*i)
      [ZMOD ((p^n:ℕ):ℤ)] := by
  obtain ⟨u,b,hu,_⟩ := strip hp hf hd
  have h : ((p^(j*2):ℕ):ℤ) ∣ ((p:ℤ)^j*i)^2 := by
    rw [Nat.cast_pow,pow_mul,mul_pow]
    exact dvd_mul_right _ _
  have ht := (linearize u x ((p:ℤ)^j*i) h).mul_left' (c:=(p:ℤ)^(t - factOrd p k))
  rw [Nat.cast_pow,← pow_add] at ht
  have hw := (ht.of_dvd (pow_dvd_pow _ he)).add_left b
  rw [mul_add,← mul_assoc,← add_assoc] at hw
  rw [Nat.cast_pow,hu,derivative_add,derivative_C,zero_add,derivative_C_mul]
  simp only [eval_add,eval_C,eval_mul]
  exact hw

end GroupIntersective.Rice
