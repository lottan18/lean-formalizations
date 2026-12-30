import LottTheorems.Simplex.LocalLimit
import LottTheorems.Simplex.CutComplete
import LottTheorems.Simplex.ArithmeticUniform

/-! Finite Fourier inversion of the Gram equations and the Gauss bound
by the image size of the symmetric differential. -/
namespace LottTheorems.Simplex.LocalGram
noncomputable section
open Matrix Finset
open scoped Classical ComplexConjugate
variable {k d p : ℕ}

def tri (F : Upper k → ZMod p) : Sym k (ZMod p) :=
  Matrix.of fun i j => if h : i ≤ j then F (pair i j h) else 0

def polar (F : Upper k → ZMod p) : Sym k (ZMod p) := tri F + (tri F)ᵀ

theorem polar_inj [Fact p.Prime] (hp : p ≠ 2) :
    Function.Injective (polar (p:=p) (k:=k)) := by
  have hu : IsUnit ((2:ℕ) : ZMod p) := by
    have hpr : p.Prime := Fact.out
    exact (ZMod.isUnit_iff_coprime 2 p).mpr (hpr.coprime_iff_not_dvd.mpr
      (fun h => hp ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h))).symm
  have htwo : (2:ZMod p) ≠ 0 := by simpa using hu.ne_zero
  intro F F' h
  funext s
  have he := congrArg (fun M => M (left s) s.1) h
  simp only [polar,tri,Matrix.add_apply,transpose_apply,of_apply,dif_pos (left_le s)] at he
  have heq : pair (left s) s.1 (left_le s) = s := rfl
  rw [heq] at he
  by_cases hle : s.1 ≤ left s
  · have h' : pair s.1 (left s) hle = s := by
      have flip (i j : Fin k) (hij : i ≤ j) (hji : j ≤ i) : pair j i hji = pair i j hij := by
        obtain rfl := le_antisymm hij hji
        rfl
      exact flip _ _ (left_le s) hle
    rw [dif_pos hle,dif_pos hle,h',← two_mul,← two_mul] at he
    exact mul_left_cancel₀ htwo he
  · simpa only [dif_neg hle,add_zero] using he

theorem polar_zero : polar (0 : Upper k → ZMod p) = 0 := by
  have hz : tri (0 : Upper k → ZMod p) = 0 := by
    ext i j
    simp [tri]
  rw [polar,hz,transpose_zero,add_zero]

def quad (F : Upper k → ZMod p) (x : Fin k → ZMod p) :=
  x ⬝ᵥ (tri F *ᵥ x)

theorem quad_sum (F : Upper k → ZMod p) (x : Fin k → ZMod p) :
    quad F x = ∑ s : Upper k, (x (left s) * x s.1) * F s := by
  simp only [quad,Matrix.mulVec,dotProduct,Finset.mul_sum]
  rw [sum_comm,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  let ι := fun a : Fin (j.val+1) => left (⟨j,a⟩ : Upper k)
  have hi : Function.Injective ι := fun _ _ h => Fin.ext (congrArg (fun z : Fin k => z.val) h)
  symm
  apply Fintype.sum_of_injective ι hi
  · intro i hn
    have hn' : ¬ i ≤ j := fun hij => hn ⟨⟨i.val,Nat.lt_succ_of_le hij⟩,rfl⟩
    simp [tri,hn']
  · intro a
    have h : ι a ≤ j := left_le ⟨j,a⟩
    rw [tri, of_apply,dif_pos h]
    change x (ι a) * x j * F ⟨j,a⟩ = x (ι a) * (F ⟨j,a⟩ * x j)
    ring

theorem quad_add (F : Upper k → ZMod p) (x y : Fin k → ZMod p) :
    quad F (x+y) = quad F x + (quad F y + (polar F *ᵥ y) ⬝ᵥ x) := by
  simp only [quad, polar, mulVec_add, add_mulVec, dotProduct_add, add_dotProduct,
    mulVec_transpose]
  rw [dotProduct_comm x (tri F *ᵥ y), Matrix.dotProduct_mulVec y (tri F) x]
  ring

variable [NeZero p]

def gauss (F : Upper k → ZMod p) : ℂ :=
  ∑ x : Fin k → ZMod p, ZMod.stdAddChar (quad F x)

theorem orth (v : Fin k → ZMod p) :
    ∑ x : Fin k → ZMod p, ZMod.stdAddChar (v ⬝ᵥ x) =
      if v = 0 then (Fintype.card (Fin k → ZMod p) : ℂ) else 0 := by
  simpa [dotChar,dotProduct] using dotChar_orthogonal 0 v

theorem char_norm (a : ZMod p) : ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem gauss_shift (F : Upper k → ZMod p) (x y : Fin k → ZMod p) :
    conj (ZMod.stdAddChar (quad F x)) * ZMod.stdAddChar (quad F (x+y)) =
      ZMod.stdAddChar (quad F y) * ZMod.stdAddChar ((polar F *ᵥ y) ⬝ᵥ x) := by
  rw [quad_add, AddChar.map_add_eq_mul,← mul_assoc,← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, char_norm,one_pow,Complex.ofReal_one,one_mul,
    AddChar.map_add_eq_mul]

theorem gauss_sq (F : Upper k → ZMod p) :
    ((‖gauss F‖^2 : ℝ) : ℂ) =
    ∑ y : Fin k → ZMod p, ZMod.stdAddChar (quad F y) *
      (if polar F *ᵥ y = 0 then (Fintype.card (Fin k → ZMod p) : ℂ) else 0) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self, gauss,map_sum, sum_mul]
  calc
    _ = ∑ x : Fin k → ZMod p, ∑ y : Fin k → ZMod p,
        ZMod.stdAddChar (quad F y) * ZMod.stdAddChar ((polar F *ᵥ y) ⬝ᵥ x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      symm
      apply Fintype.sum_equiv (Equiv.addLeft x)
      intro y
      exact (gauss_shift F x y).symm
    _ = _ := by
      rw [sum_comm]
      simp_rw [← Finset.mul_sum, orth]

def oneColumn (F : Upper k → ZMod p) : ℂ :=
  gauss F / (Fintype.card (Fin k → ZMod p) : ℂ)

theorem oneColumn_sq (F : Upper k → ZMod p) :
    ‖oneColumn F‖^2 ≤ (matrixImageCard (polar F) : ℝ)⁻¹ := by
  let A := (polar F).mulVecLin.toAddMonoidHom
  let N := Fintype.card (Fin k → ZMod p)
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk : Nat.card A.ker * matrixImageCard (polar F) = N := by
    have h := AddSubgroup.card_mul_index A.ker
    rw [AddSubgroup.index_ker,Nat.card_eq_fintype_card (α:=Fin k → ZMod p)] at h
    exact h
  have hb : ‖gauss F‖^2 ≤ (Nat.card A.ker : ℝ) * N := by
    rw [← Real.norm_of_nonneg (sq_nonneg ‖gauss F‖), ← Complex.norm_real, gauss_sq]
    apply (norm_sum_le _ _).trans
    have hcard : Nat.card A.ker = (univ.filter fun y => polar F *ᵥ y = 0).card := by
      change Nat.card {y // polar F *ᵥ y = 0} = _
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_subtype (fun y => polar F *ᵥ y = 0)
    rw [hcard,← nsmul_eq_mul, ← Finset.sum_const,Finset.sum_filter]
    exact le_of_eq (Finset.sum_congr rfl fun y _ => by
      by_cases hy : polar F *ᵥ y = 0 <;> simp [hy,N])
  have hr : 0 < (matrixImageCard (polar F):ℝ) := Nat.cast_pos.mpr (matrixImageCard_pos _)
  have hk' : (Nat.card A.ker:ℝ) * matrixImageCard (polar F) = N := by exact_mod_cast hk
  rw [oneColumn,norm_div,Complex.norm_natCast,div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hN)).mpr
  apply hb.trans
  change _ ≤ _ * (N:ℝ)^2
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ hr).mpr
  rw [mul_right_comm,hk',sq]

theorem oneColumn_pow (F : Upper k → ZMod p) (d : ℕ) :
    ‖oneColumn F‖^d ≤ matrixWeight ((d:ℝ)/2) (polar F) := by
  have hx : 0 < (matrixImageCard (polar F):ℝ) := Nat.cast_pos.mpr (matrixImageCard_pos _)
  have h := Real.rpow_le_rpow (sq_nonneg _) (oneColumn_sq F)
    (show (0:ℝ) ≤ (d:ℝ)/2 by positivity)
  rw [← Real.rpow_natCast_mul (norm_nonneg _), Real.inv_rpow hx.le] at h
  rw [matrixWeight, Real.rpow_neg hx.le]
  simpa only [Nat.cast_ofNat, show (2:ℝ)*((d:ℝ)/2) = d by ring,Real.rpow_natCast] using h

end
end LottTheorems.Simplex.LocalGram

