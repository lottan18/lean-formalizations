import FunctionFieldBourgain.ECCondition

/-! # Finite form of Kuo–Liu–Zhao (2.1)
Only the first Lᵢ digits enter an exponential sum on this box.
Use the uniform distribution of these digits in place of torus integrals. -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Polynomial Finset LLWProof
open scoped Classical ComplexConjugate
variable {I J F : Type*} [Fintype I] [DecidableEq I] [Field F] [Fintype F] {L : I → ℕ}

abbrev Frequency (F : Type*) (L : I → ℕ) := ∀ i, Fin (L i) → F

def pairing (v : Frequency F L) (x : I → F[X]) := ∏ i, char (v i) (x i)

theorem cube_orthogonality {x y : I → F[X]}
    (hx : ∀ i, x i ∈ ball F (L i)) (hy : ∀ i, y i ∈ ball F (L i)) :
    (∑ v : Frequency F L, conj (pairing v x) * pairing v y) =
      if y = x then (Fintype.card F:ℂ)^(∑ i, L i) else 0 := by
  have he := prod_univ_sum (fun i => (univ : Finset (Fin (L i) → F)))
    (fun i v => conj (char v (x i)) * char v (y i))
  simp only [Fintype.piFinset_univ] at he
  simp only [pairing,map_prod,← prod_mul_distrib,← he]
  split_ifs with h
  · subst y
    rw [← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun i _ => by rw [char_ortho (hx i) (hx i),if_pos rfl]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    rw [char_ortho (hx i) (hy i),if_neg hi]

theorem orthogonality (A : Finset J) (f : J → I → F[X])
    (hf : ∀ x ∈ A, ∀ i, f x i ∈ ball F (L i)) :
    (∑ v : Frequency F L, ‖∑ x ∈ A, pairing v (f x)‖^2) =
      (Fintype.card F:ℝ)^(∑ i, L i) *
        ∑ x ∈ A, ∑ y ∈ A, if f y = f x then (1:ℝ) else 0 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.sq_norm,Complex.normSq_eq_conj_mul_self,map_sum]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [cube_orthogonality (hf x hx) (hf y hy)]
  split <;> simp

omit [DecidableEq I] in
theorem pairing_sum (v : Frequency F L) (A : Finset J) (g : J → I → F[X]) :
    pairing v (fun i => ∑ j ∈ A, g j i) = ∏ j ∈ A, pairing v (g j) := by
  induction A using Finset.induction_on with
  | empty => simp [pairing,char]
  | @insert j A hj ih =>
    rw [prod_insert hj,← ih]
    simp only [pairing,char,sum_insert hj,coeff_add,mul_add,sum_add_distrib,
      AddChar.map_add_eq_mul,prod_mul_distrib]

theorem moment_identity (L : I → ℕ) (t s : ℕ) (f : F[X] → I → F[X])
    (hf : ∀ w ∈ tuples F s t, ∀ i, (∑ j, f (w j) i) ∈ ball F (L i)) :
    (∑ v : Frequency F L, ‖∑ x ∈ ball F t, pairing v (f x)‖^(2*s)) =
      (Fintype.card F:ℝ)^(∑ i, L i) *
        ∑ w ∈ tuples F s t, ∑ u ∈ tuples F s t,
          if (fun i => ∑ j, f (u j) i) = (fun i => ∑ j, f (w j) i) then (1:ℝ) else 0 := by
  rw [← orthogonality _ _ hf]
  apply sum_congr rfl
  intro v _
  have he := prod_univ_sum (fun _ : Fin s => ball F t) (fun _ x => pairing v (f x))
  simp only [prod_const,card_univ,Fintype.card_fin] at he
  rw [Nat.mul_comm,pow_mul,← norm_pow,he]
  congr 2
  exact sum_congr rfl fun w _ => (pairing_sum v univ (fun j => f (w j))).symm

end FunctionFieldBourgain.EC
