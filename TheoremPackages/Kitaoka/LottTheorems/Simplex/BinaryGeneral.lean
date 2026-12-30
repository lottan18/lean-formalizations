import LottTheorems.Simplex.LocalDensity

/-!
# A dyadic seed for every integral Gram target

Append one coordinate to the old binary rows U and their dual V. The
linear combinations of U have pairwise products divisible by four and
squared lengths divisible by eight. The new coordinate chooses the parity
of each target diagonal. An upper triangular correction in the U directions
then gives the required entries at both precisions.
-/

namespace LottTheorems.Simplex
noncomputable section
open Matrix Finset
namespace LocalGram
variable {k d : ℕ}

theorem binaryDual_gram (hd : (k+1)*4 ≤ d) (i j : Fin k) :
    pad hd (binaryDual i) ⬝ᵥ pad hd (binaryDual j) = if i=j then 1 else 0 := by
  rw [pad_dot, Fin.sum_univ_succ]
  simp only [binaryDual,Fin.cons_zero,Fin.cons_succ,zero_dotProduct,zero_add]
  have he (a : Fin k) :
      (if i=a then (![(1:ℤ),0,0,0]) else 0) ⬝ᵥ
      (if j=a then (![(1:ℤ),0,0,0]) else 0) =
        if i=a then (if j=a then 1 else 0) else 0 := by
    split_ifs <;> simp [dotProduct,Fin.sum_univ_succ]
  simp only [he,sum_ite_eq,mem_univ,if_true]
  simp [eq_comm]

namespace Binary
variable {U V : Rows k d ℤ}

theorem four (hu : ∀ i j, U i ⬝ᵥ U j = if i=j then 8 else 4)
    (a : Fin k → ℤ) (s : Finset (Fin k)) (i : Fin k) :
    (4:ℤ) ∣ U i ⬝ᵥ (∑ j ∈ s, a j • U j) := by
  rw [dotProduct_sum]
  apply dvd_sum
  intro j _
  rw [dotProduct_smul, smul_eq_mul, hu]
  exact dvd_mul_of_dvd_right (by split <;> norm_num) _

theorem eight (hu : ∀ i j, U i ⬝ᵥ U j = if i=j then 8 else 4)
    (a : Fin k → ℤ) (s : Finset (Fin k)) :
    (8:ℤ) ∣ (∑ j ∈ s, a j • U j) ⬝ᵥ (∑ j ∈ s, a j • U j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let z := ∑ j ∈ s, a j • U j
    have he : (a i • U i + z) ⬝ᵥ (a i • U i + z) =
        a i^2 * 8 + 2 * a i * (U i ⬝ᵥ z) + z ⬝ᵥ z := by
      simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
        smul_eq_mul,hu,if_true,dotProduct_comm z (U i)]
      ring
    rw [sum_insert hi]
    change (8:ℤ) ∣ (a i • U i + z) ⬝ᵥ (a i • U i + z)
    rw [he]
    obtain ⟨m,hm⟩ := four hu a s i
    change U i ⬝ᵥ z = _ at hm
    rw [hm]
    exact dvd_add (dvd_add (dvd_mul_left _ _) ⟨a i*m,by ring⟩) ih

theorem evaluates (hv : ∀ i j, V i ⬝ᵥ U j = if i=j then 1 else 0)
    (a : Fin k → ℤ) (i : Fin k) : V i ⬝ᵥ (∑ j, a j • U j) = a i := by
  simp only [dotProduct_sum,dotProduct_smul,smul_eq_mul,hv]
  simp

theorem diagonal (t : ℤ) : ∃ b a : ℤ, (b=0 ∨ b=1) ∧ 1+b*b+2*a = t := by
  rcases Int.even_or_odd (t-1) with ⟨a,ha⟩ | ⟨a,ha⟩
  · exact ⟨0,a,Or.inl rfl,by linarith⟩
  · exact ⟨1,a,Or.inr rfl,by linarith⟩

theorem construct (G : Rows k k ℤ)
    (hu : ∀ i j, U i ⬝ᵥ U j = if i=j then 8 else 4)
    (hv : ∀ i j, V i ⬝ᵥ U j = if i=j then 1 else 0)
    (hw : ∀ i j, V i ⬝ᵥ V j = if i=j then 1 else 0) :
    ∃ X : Rows k (d+1) ℤ, Good G 2 1 2 X ∧ HasDual (red 2 X) := by
  choose b a _ ha using fun i => diagonal (G i i)
  let A (i j : Fin k) := if i=j then a i else if i<j then G i j - b i*b j else 0
  let Y (i : Fin k) := ∑ j, A i j • U j
  let X (i : Fin k) := vecCons (b i) (V i + Y i)
  let D (i : Fin k) := vecCons 0 (U i)
  have hprod (i j : Fin k) : X i ⬝ᵥ X j =
      b i*b j + (if i=j then 1 else 0) + A j i + A i j + Y i ⬝ᵥ Y j := by
    unfold X
    rw [cons_dotProduct_cons,add_dotProduct,dotProduct_add,dotProduct_add,
      hw,dotProduct_comm (Y i) (V j)]
    rw [show V i ⬝ᵥ Y j = A j i from evaluates hv _ _,
      show V j ⬝ᵥ Y i = A i j from evaluates hv _ _]
    ring
  refine ⟨X,?_,red 2 D,?_⟩
  · intro i j hij
    rw [hprod]
    rcases hij.eq_or_lt with rfl|h
    · have he : b i * b i + 1 + A i i + A i i = G i i := by
        simp only [A, if_true]
        linarith [ha i]
      rw [if_pos rfl,if_pos rfl,he,add_sub_cancel_left]
      exact eight hu _ _
    · have he : b i * b j + 0 + A j i + A i j = G i j := by
        simp only [A,if_neg h.ne',if_neg h.not_gt,if_neg h.ne,if_pos h]
        ring
      rw [if_neg h.ne,if_neg h.ne,he,add_sub_cancel_left]
      change (4:ℤ) ∣ (∑ z, A i z • U z) ⬝ᵥ Y j
      rw [sum_dotProduct]
      apply dvd_sum
      intro z _
      rw [smul_dotProduct,smul_eq_mul]
      exact dvd_mul_of_dvd_right (four hu _ _ _) _
  · intro i j
    rw [← red_dot]
    have he : D i ⬝ᵥ X j = (if i=j then 1 else 0) + U i ⬝ᵥ Y j := by
      unfold D X
      rw [cons_dotProduct_cons,zero_mul,zero_add,dotProduct_add,dotProduct_comm (U i) (V j),hv]
      simp [eq_comm]
    have hz : ((U i ⬝ᵥ Y j : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans (by norm_num) (four hu _ _ _))
    rw [he,Int.cast_add,hz,add_zero]
    split <;> simp

end Binary

theorem binary_seed_integral (G : Rows k k ℤ) (hd : 4*k+5 ≤ d) :
    1 ≤ Nat.card (Regular G d 2 1 2) := by
  cases d with
  | zero => omega
  | succ d =>
    have h : (k+1)*4 ≤ d := by omega
    obtain ⟨X,hX,hV⟩ := Binary.construct G (binaryRows_gram h) (binaryRows_dual h)
      (binaryDual_gram h)
    have : Nonempty (Regular G (d+1) 2 1 2) := ⟨⟨red (2^2) X,X,rfl,hX,hV⟩⟩
    exact Nat.card_pos

theorem binary_seed_general (Δ : Fin (k+1) → Point d) (n : ℕ) (hd : 4*k+8 ≤ d) :
    1 ≤ Nat.card (Regular (target Δ n) d 2 1 2) :=
  binary_seed_integral _ (by omega)

theorem binary_first_general (Δ : Fin (k+1) → Point d) (n : ℕ) (hd : 4*k+8 ≤ d) :
    1 ≤ residueGramCount Δ 2 n := by
  have h := binary_seed_general Δ n hd
  obtain ⟨⟨_,X,_,hX,hV⟩⟩ := (Nat.card_pos_iff.mp h).1
  have hm : Good (target Δ n) 2 1 1 X := by
    intro i j hij
    apply dvd_trans _ (hX i j hij)
    exact mul_dvd_mul (pow_dvd_pow _ (by norm_num)) dvd_rfl
  have : Nonempty (Regular (target Δ n) d 2 1 1) := ⟨⟨red (2^1) X,X,rfl,hm,hV⟩⟩
  exact (show 1 ≤ Nat.card (Regular (target Δ n) d 2 1 1) from Nat.card_pos).trans
    (by simpa only [pow_one] using regular_le_count (p:=2) Δ n 1 1)

end LocalGram
open LocalGram
variable {k d : ℕ}

/-- A positive lower bound at two for every positive multiplier. -/
theorem two_local_density_ge_general (Δ : Fin (k+1) → Point d) (ρ : GramLocalDensities Δ)
    (n : ℕ) (hn : 0 < n) (hd : 4*k+8 ≤ d) :
    (2:ℝ)^((k:ℝ)*((k:ℝ)+1-2*d)) ≤ ρ.atPrime n ⟨2,Nat.prime_two⟩ := by
  apply le_trans _ (mass_le_density (b:=1) (μ:=1) Δ ρ n hn ⟨2,Nat.prime_two⟩
    (by norm_num) (by simp))
  change _ ≤ factor k d 2 2 * (Nat.card (Regular (target Δ n) d 2 1 2) : ℝ)
  have hfac : factor k d 2 2 = (2:ℝ)^((k:ℝ)*((k:ℝ)+1-2*d)) := by
    unfold factor
    push_cast
    congr 1
    ring
  rw [← hfac]
  exact le_mul_of_one_le_right (factor_pos _ _ _ _).le (by exact_mod_cast binary_seed_general Δ n hd)

end
end LottTheorems.Simplex
