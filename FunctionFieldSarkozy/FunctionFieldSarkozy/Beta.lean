import FunctionFieldSarkozy.Local

/-! §5, Proposition 5.6. Multiplication of the local Fourier series. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {R : ℕ}

abbrev Res (p : primes K R) := AdjoinRoot p.val

instance resFintype (p : primes K R) : Fintype (Res p) := by
  let : Module.Finite K (AdjoinRoot p.val) := (mem_primes.mp p.property).2.2.finite_adjoinRoot
  let : Finite (Res p) := Module.finite_of_finite K
  exact Fintype.ofFinite _

theorem res_card (p : primes K R) : Fintype.card (Res p) = Fintype.card K ^ p.val.natDegree := by
  rw [Module.card_eq_pow_finrank (K:=K),
    (AdjoinRoot.powerBasis (mem_primes.mp p.property).2.1.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim]

theorem res_large (p : primes K R) : 1 < (Fintype.card (Res p):ℝ) := by
  rw [res_card]
  exact_mod_cast Nat.one_lt_pow (mem_primes.mp p.property).2.1.natDegree_pos.ne'
    (Fintype.one_lt_card (α:=K))

theorem res_two_ne_zero (h : ringChar K ≠ 2) (p : primes K R) : (2 : Res p) ≠ 0 := by
  have ht : (2:K) ≠ 0 := by
    intro he
    exact h (ringChar.eq_iff.mpr ((CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa)))
  have ht' : (2:K[X]) ≠ 0 := by simpa only [map_ofNat] using (show C (2:K) ≠ 0 by simp [ht])
  rw [← map_ofNat (AdjoinRoot.mk p.val) 2,Ne,AdjoinRoot.mk_eq_zero]
  exact not_dvd_of_natDegree_lt ht' (by simpa using (mem_primes.mp p.property).2.1.natDegree_pos)

abbrev LocalTuple (K : Type*) [Field K] [Fintype K] (R : ℕ) :=
  (p : primes K R) → AddChar (Res p) ℂ

def combined (v : LocalTuple K R) : AddChar K[X] ℂ :=
  ∏ p, (v p).compAddMonoidHom (AdjoinRoot.mk p.val).toAddMonoidHom

def amplitude (v : LocalTuple K R) : ℝ :=
  ∏ p, normFactor (Fintype.card (Res p)) * uHat (v p)

/-- Collect terms with the same frequency. The trivial character represents frequency zero. -/
def beta (R : ℕ) (χ : AddChar K[X] ℂ) : ℝ :=
  ∑ v : LocalTuple K R, if combined v = χ then amplitude v else 0

def full (R : ℕ) (f : K[X]) : ℝ :=
  ∏ p : primes K R, lambdaLocal (AdjoinRoot.mk p.val (f+1)) *
    lambdaLocal (AdjoinRoot.mk p.val (f-1)) * hLocal (AdjoinRoot.mk p.val f)

theorem full_expansion (h : ringChar K ≠ 2) (R : ℕ) (f : K[X]) :
    (full R f:ℂ) = ∑ v : LocalTuple K R, (amplitude v:ℂ) * combined v f := by
  have hp (p : primes K R) :
      lambdaLocal (AdjoinRoot.mk p.val (f+1)) * lambdaLocal (AdjoinRoot.mk p.val (f-1)) *
        hLocal (AdjoinRoot.mk p.val f) =
      normFactor (Fintype.card (Res p)) * u (AdjoinRoot.mk p.val f) := by
    let : Nontrivial (Res p) := Fintype.one_lt_card_iff_nontrivial.mp
      (by exact_mod_cast res_large p)
    rw [map_add,map_sub,map_one,local_identity (res_two_ne_zero h p)]
  simp only [full,hp,Complex.ofReal_prod,Complex.ofReal_mul,← u_inversion,mul_sum]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro v _
  simp only [amplitude,combined,Complex.ofReal_prod,Complex.ofReal_mul,AddChar.prod_apply,
    AddChar.compAddMonoidHom_apply,RingHom.toAddMonoidHom_eq_coe,← prod_mul_distrib,
    mul_assoc]
  rfl

theorem amplitude_nonneg (v : LocalTuple K R) : 0 ≤ amplitude v :=
  prod_nonneg fun p _ => mul_nonneg (normFactor_pos (res_large p)).le (uHat_nonneg _)

theorem beta_nonneg (R : ℕ) (χ : AddChar K[X] ℂ) : 0 ≤ beta R χ := by
  apply sum_nonneg
  intro v _
  split
  · exact amplitude_nonneg v
  · exact le_rfl

theorem beta_one (K : Type*) [Field K] [Fintype K] (R : ℕ) :
    1 ≤ beta R (1 : AddChar K[X] ℂ) := by
  let v : LocalTuple K R := fun _ => 1
  have he : combined v = 1 := by
    ext f
    simp [combined,v,AddChar.prod_apply]
  unfold beta
  apply le_trans _ (single_le_sum (f:=fun w : LocalTuple K R =>
    if combined w = 1 then amplitude w else 0) ?_ (mem_univ v))
  · rw [if_pos he]
    apply Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) le_rfl
    intro p _
    rw [show v p = 1 from rfl,uHat_one]
    exact normFactor_one (res_large p)
  · intro w _
    split
    · exact amplitude_nonneg w
    · exact le_rfl

theorem proposition_5_6 (K : Type*) [Field K] [Fintype K] (R : ℕ) :
    (∀ χ : AddChar K[X] ℂ, 0 ≤ beta R χ) ∧ 1 ≤ beta R (1 : AddChar K[X] ℂ) :=
  ⟨beta_nonneg R,beta_one K R⟩

end
end FunctionFieldSarkozy.Paper
