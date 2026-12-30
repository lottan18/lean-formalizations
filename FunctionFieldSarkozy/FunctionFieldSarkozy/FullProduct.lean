import FunctionFieldSarkozy.TailSum

/-! §4. The local Fourier expansions and their full squarefree products. -/
namespace FunctionFieldSarkozy.Paper.Tail
open Polynomial Finset
open scoped Classical
noncomputable section

section Local
variable {A : Type*} [CommRing A] [Fintype A]

def euler (b : ℝ → ℝ) (x : A) : ℂ :=
  ∑ χ : AddChar A ℂ, (↑(if χ = 1 then (1:ℝ) else b (Fintype.card A)) : ℂ)*χ x

theorem euler_formula (b : ℝ → ℝ) (x : A) :
    euler b x = (b (Fintype.card A):ℂ)*(if x = 0 then (Fintype.card A:ℂ) else 0) +
      (1-b (Fintype.card A)) := by
  unfold euler
  rw [← AddChar.sum_apply_eq_ite x,mul_sum]
  have hh : (1:ℂ)-b (Fintype.card A) = ∑ χ : AddChar A ℂ,
      if χ = 1 then (1:ℂ)-b (Fintype.card A) else 0 := by simp
  conv_rhs => rhs; rw [hh]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro χ _
  by_cases he : χ = 1
  · simp [he]
  · simp [he]

theorem lambda_expansion (hq : 1 < (Fintype.card A:ℝ)) (x : A) :
    (lambdaLocal x:ℂ) = euler aLambda x := by
  have h0 : (Fintype.card A:ℂ)-1 ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hq.ne')
  rw [euler_formula,aLambda,lambdaLocal]
  split <;> push_cast <;> field_simp <;> ring

theorem h_expansion (x : A) : (hLocal x:ℂ) = euler aH x := by
  have h0 : (Fintype.card A:ℂ)+3 ≠ 0 := by
    exact_mod_cast (show (Fintype.card A:ℕ)+3 ≠ 0 by omega)
  rw [euler_formula,aH,hLocal]
  split <;> push_cast <;> field_simp <;> ring

end Local

variable {K : Type*} [Field K] [Fintype K] {R X : ℕ}

def ram (b : ℝ → ℝ) (s : K[X]) := ∏ p ∈ factors s, b (size p)

theorem ram_eq (b : ℝ → ℝ) (v : LocalTuple K R) :
    ram b (modulus v) = ∏ p, if v p = 1 then 1 else b (Fintype.card (Res p)) := by
  let g := fun p : K[X] => if p ∣ modulus v then b (size p) else 1
  have he : ∏ p ∈ primes K (modulus v).natDegree, g p = ∏ p ∈ primes K R, g p := by
    have aux (M : ℕ) (h : ∀ p ∈ factors (modulus v), p ∈ primes K M) :
        ∏ p ∈ primes K M, g p = ram b (modulus v) := by
      unfold g ram
      rw [← prod_filter]
      apply prod_congr _ (fun _ _ => rfl)
      ext p
      rw [mem_filter]
      constructor
      · rintro ⟨hp,hd⟩
        exact mem_filter.mpr ⟨mem_primes.mpr ⟨natDegree_le_of_dvd hd (modulus_monic v).ne_zero,
          (mem_primes.mp hp).2⟩,hd⟩
      · exact fun hp => ⟨h _ hp,(mem_filter.mp hp).2⟩
    apply Eq.trans (aux _ (fun _ h => (mem_filter.mp h).1))
    symm
    apply aux
    intro p hp
    have hi := (mem_primes.mp (mem_filter.mp hp).1).2
    have hd := (mem_filter.mp hp).2.trans (modulus_dvd_primorial v)
    obtain ⟨q,hq,hpq⟩ := (hi.1.prime.dvd_finsetProd_iff (S:=primes K R) id).mp hd
    have hh := (mem_primes.mp hq).2
    rwa [(hi.1.associated_of_dvd hh.1 hpq).eq_of_normalized hi.2.normalize_eq_self
      hh.2.normalize_eq_self]
  unfold ram factors
  rw [prod_filter]
  refine he.trans ?_
  rw [← prod_attach (primes K R) g]
  apply prod_congr rfl
  intro p _
  unfold g
  rw [active_iff v p,res_card,Nat.cast_pow,size]
  by_cases h : v p = 1 <;> simp [h]

def unrestricted (b : ℝ → ℝ) (R : ℕ) (f : K[X]) : ℂ :=
  ∑ v : LocalTuple K R, (ram b (modulus v):ℂ) * combined v f

theorem unrestricted_product (b : ℝ → ℝ) (R : ℕ) (f : K[X]) :
    unrestricted b R f = ∏ p : primes K R, euler b (AdjoinRoot.mk p.val f) := by
  unfold unrestricted euler
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro v _
  rw [ram_eq,Complex.ofReal_prod,combined,AddChar.prod_apply,← prod_mul_distrib]
  rfl

theorem full_product (R : ℕ) (f : K[X]) :
    (full R f:ℂ) = unrestricted aLambda R (f+1) * unrestricted aLambda R (f-1) *
      unrestricted aH R f := by
  simp only [full,Complex.ofReal_prod,Complex.ofReal_mul,unrestricted_product,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  rw [lambda_expansion (res_large p),lambda_expansion (res_large p),h_expansion]

end
end FunctionFieldSarkozy.Paper.Tail
