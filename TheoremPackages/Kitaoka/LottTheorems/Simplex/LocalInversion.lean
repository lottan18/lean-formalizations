import LottTheorems.Simplex.LocalFourier

/-! Fourier inversion at the first residue level, with exactly one
frequency per independent Gram constraint. -/
namespace LottTheorems.Simplex.LocalGram
noncomputable section
open Matrix Finset
open scoped Classical ComplexConjugate
variable {k d p : ℕ} [NeZero p]

def extract (M : Sym k (ZMod p)) (s : Upper k) := M (left s) s.1

omit [NeZero p] in
theorem extract_eq {A B : Sym k (ZMod p)} (hA : Aᵀ = A) (hB : Bᵀ = B) :
    extract A = extract B ↔ A = B := by
  constructor
  · intro h
    ext i j
    rcases le_total i j with hle|hle
    · exact congrFun h (pair i j hle)
    · have ha : A j i = A i j := congrArg (fun M => M i j) hA
      have hb : B j i = B i j := congrArg (fun M => M i j) hB
      rw [← ha,← hb]
      exact congrFun h (pair j i hle)
  · exact fun h => congrArg extract h

theorem phase_diagonal (F : Upper k → ZMod p) (X : Rows k d (ZMod p)) :
    dotChar (extract (gram X)) F = ∏ j, ZMod.stdAddChar (quad F fun i => X i j) := by
  have hchar (s : Finset (Fin d)) (a : Fin d → ZMod p) :
      ZMod.stdAddChar (∑ j ∈ s, a j) = ∏ j ∈ s, ZMod.stdAddChar (a j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi,AddChar.map_add_eq_mul,ih]
  rw [dotChar,← hchar _ (fun j => quad F fun i => X i j)]
  simp only [extract,gram,Matrix.mul_apply,transpose_apply,of_apply,sum_mul,quad_sum]
  rw [sum_comm]

theorem columns_sum (F : Upper k → ZMod p) (d : ℕ) :
    ∑ X : Rows k d (ZMod p), dotChar (extract (gram X)) F = gauss F ^ d := by
  have h : gauss F ^ d = ∏ _ : Fin d, (∑ x, ZMod.stdAddChar (quad F x)) := by
    simp [gauss]
  rw [h,Fintype.prod_sum (fun _ : Fin d => fun x => ZMod.stdAddChar (quad F x))]
  apply Fintype.sum_equiv (Equiv.piComm (fun _ : Fin k => fun _ : Fin d => ZMod p))
  intro X
  exact phase_diagonal F X

def term (G : Sym k (ZMod p)) (d : ℕ) (F : Upper k → ZMod p) : ℂ :=
  conj (dotChar (extract G) F) * (oneColumn F)^d

theorem term_zero (G : Sym k (ZMod p)) (d : ℕ) : term G d 0 = 1 := by
  have ht : tri (0 : Upper k → ZMod p) = 0 := by
    ext i j
    simp [tri]
  have hh : gauss (0 : Upper k → ZMod p) = (Fintype.card (Fin k → ZMod p) : ℂ) := by
    simp [gauss,quad,ht]
  simp [term,dotChar,oneColumn,hh]

theorem terms_sum (G : Sym k (ZMod p)) (hG : Gᵀ = G) (d : ℕ) :
    (∑ F, term G d F) * (p:ℂ)^(d*k) =
    (Nat.card {U : Rows k d (ZMod p) // gram U = G} : ℂ) * (p:ℂ)^(Nat.card (Upper k)) := by
  let N := (Fintype.card (Fin k → ZMod p):ℂ)
  have hN : N ≠ 0 := by unfold N; exact_mod_cast Fintype.card_pos.ne'
  have hN' : (p:ℂ)^(d*k) = N^d := by
    simp [N,ZMod.card, ← pow_mul,mul_comm]
  have freq (F : Upper k → ZMod p) : term G d F * N^d =
      ∑ U : Rows k d (ZMod p), conj (dotChar (extract G) F) * dotChar (extract (gram U)) F := by
    rw [← Finset.mul_sum, columns_sum]
    change conj _ * (gauss F / N)^d * N^d = _
    rw [mul_assoc,← mul_pow,div_mul_cancel₀ _ hN]
  have ortho (U : Rows k d (ZMod p)) :
      ∑ F, conj (dotChar (extract G) F) * dotChar (extract (gram U)) F =
      if gram U = G then (p:ℂ)^(Nat.card (Upper k)) else 0 := by
    have hu : (gram U)ᵀ = gram U := by simp [gram,transpose_mul]
    rw [dotChar_orthogonal]
    simp only [extract_eq hu hG,Fintype.card_fun,ZMod.card,Nat.cast_pow,Nat.card_eq_fintype_card]
  rw [hN',Finset.sum_mul]
  simp_rw [freq]
  rw [sum_comm]
  simp_rw [ortho]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
    Nat.card_eq_fintype_card (α:={U : Rows k d (ZMod p) // gram U = G}),Fintype.card_subtype]

theorem normalized_first (Δ : Fin (k+1) → Point d) (n : ℕ) (q : Nat.Primes) [NeZero q.val] :
    (normalizedGramCount Δ n q 1 : ℂ) =
      ∑ F, term (gramTarget Δ n q.val) d F := by
  have hfac := factor_step k d q.val 0
  rw [show factor k d q.val 0 = 1 by simp [factor],one_mul] at hfac
  have hc := congrArg Complex.ofReal hfac
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast] at hc
  have hq : (q.val:ℂ) ≠ 0 := by exact_mod_cast q.property.ne_zero
  apply mul_right_cancel₀ (pow_ne_zero (d*k) hq)
  rw [terms_sum _ (gramTarget_symm _ _ _), ← count_eq]
  change ((factor k d q.val 1 * (residueGramCount Δ (q.val^1) n : ℝ) : ℝ) : ℂ) * _ = _
  rw [pow_one,Complex.ofReal_mul,Complex.ofReal_natCast,mul_right_comm,hc,mul_comm]

end
end LottTheorems.Simplex.LocalGram

