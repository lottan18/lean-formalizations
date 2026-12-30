import FunctionFieldBourgain.LLWSpacing

/-! # The finite large sieve for Lê–Liu–Wooley (3.9)
For the separation used here, the first L coefficients already distinguish
the frequencies. Parseval therefore proves the required case of Theorem 2.2. -/
noncomputable section
namespace FunctionFieldBourgain.LLWProof
open Polynomial Finset
open scoped Classical ComplexConjugate
variable {F ι : Type*} [Field F] [Fintype F] {L : ℕ}

def digits (L : ℕ) (α : Torus F) (j : Fin L) : F := α (X^j.val)

def char (v : Fin L → F) (x : F[X]) : ℂ :=
  traceCharacter F (∑ j, v j * x.coeff j.val)

theorem char_digits (α : Torus F) {x : F[X]} (hx : x ∈ ball F L) :
    char (digits L α) x = traceCharacter F (α x) := by
  by_cases hz : x = 0
  · simp [hz,char]
  have h := mem_ball.mp hx
  rw [degree_eq_natDegree hz] at h
  unfold char digits
  congr 1
  conv_rhs => rw [x.as_sum_range_C_mul_X_pow' (WithBot.coe_lt_coe.mp h),map_sum]
  simp only [← smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm (x.coeff _)]
  exact Fin.sum_univ_eq_sum_range (fun j => α (X^j) * x.coeff j) _

theorem char_ortho {x y : F[X]} (hx : x ∈ ball F L) (hy : y ∈ ball F L) :
    (∑ v : Fin L → F, conj (char v x) * char v y) =
      if y=x then (Fintype.card F:ℂ)^L else 0 := by
  let ψ : AddChar (Fin L → F) ℂ := {
    toFun v := char v (y-x)
    map_zero_eq_one' := by simp [char]
    map_add_eq_mul' v w := by
      simp [char,add_mul,sum_add_distrib,AddChar.map_add_eq_mul] }
  have hχ (v : Fin L → F) : conj (char v x) * char v y = ψ v := by
    change _ = char v (y-x)
    simp only [char,coeff_sub,mul_sub,sum_sub_distrib]
    rw [sub_eq_neg_add,AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj]
  simp_rw [hχ]
  split_ifs with he
  · have ht : ∀ v, ψ v = 1 := fun v => by
      change char v (y-x) = 1
      simp [he,char]
    simp [ht]
  · have hz := sub_ne_zero.mpr he
    have hd := (degree_sub_le y x).trans_lt (max_lt (mem_ball.mp hy) (mem_ball.mp hx))
    rw [degree_eq_natDegree hz] at hd
    let j : Fin L := ⟨(y-x).natDegree,WithBot.coe_lt_coe.mp hd⟩
    have hj : (y-x).coeff j.val ≠ 0 := leadingCoeff_ne_zero.mpr hz
    obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp (traceCharacter_ne_one F)
    let v : Fin L → F := fun i => if i=j then a / (y-x).coeff j.val else 0
    apply AddChar.sum_eq_zero_of_ne_one
    apply AddChar.ne_one_iff.mpr
    refine ⟨v,?_⟩
    change char v (y-x) ≠ 1
    rw [char,sum_eq_single j]
    · simpa only [v,↓reduceIte,div_mul_cancel₀ _ hj] using ha
    · intro i _ hi; simp [v,hi]
    · simp

theorem char_parseval (b : F[X] → ℂ) (L : ℕ) :
    (∑ v : Fin L → F, ‖∑ x ∈ ball F L, b x * char v x‖^2) =
      (Fintype.card F:ℝ)^L * ∑ x ∈ ball F L, ‖b x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.sq_norm,Complex.normSq_eq_conj_mul_self,map_sum,map_mul]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm,sum_eq_single x]
  · have ho := char_ortho hx hx
    rw [if_pos rfl] at ho
    rw [← ho,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  · intro y hy hne
    have ho := char_ortho hx hy
    rw [if_neg hne] at ho
    trans conj (b x) * b y * (∑ v : Fin L → F, conj (char v x) * char v y)
    · rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · rw [ho,mul_zero]
  · exact fun h => (h hx).elim

/-- Theorem 2.2 in the range of separation used in (3.9). -/
theorem large_sieve (S : Finset ι) (α : ι → Torus F)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬Close L (α i - α j))
    (b : F[X] → ℂ) :
    (∑ i ∈ S, ‖∑ x ∈ ball F L, b x * traceCharacter F (α i x)‖^2) ≤
      (Fintype.card F:ℝ)^L * ∑ x ∈ ball F L, ‖b x‖^2 := by
  let u := fun i => digits L (α i)
  have hu : Set.InjOn u S := by
    intro i hi j hj he
    by_contra hne
    apply hs i hi j hj hne
    apply close_monomials
    intro t
    exact sub_eq_zero.mpr (congrFun he t)
  rw [← char_parseval]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (S.image u))
    (fun _ _ _ => by positivity))
  rw [sum_image hu]
  apply le_of_eq
  exact sum_congr rfl fun i _ => by
    rw [sum_congr rfl (fun x hx => congrArg (b x * ·) (char_digits (α i) hx).symm)]

end FunctionFieldBourgain.LLWProof
