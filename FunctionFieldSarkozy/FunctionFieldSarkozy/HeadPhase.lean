import FunctionFieldSarkozy.Head

/-! Factoring the error phase through the leading coefficients. -/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {ℓ n : ℕ} {η : AddChar K[X] ℂ}

def cut (n : ℕ) (c : Fin ℓ → K) : K[X] :=
  ∑ i : Fin ℓ, C (c i) * X^(n-(i.val+1))

def digits (ℓ n : ℕ) (f : K[X]) (i : Fin ℓ) := f.coeff (n-(i.val+1))

theorem cut_high (hn : 0 < n) (c : Fin ℓ → K) {m : ℕ} (hm : n ≤ m) :
    (cut n c).coeff m = 0 := by
  rw [cut,finsetSum_coeff]
  exact sum_eq_zero fun i _ => by rw [coeff_C_mul_X_pow,if_neg (by omega)]

theorem cut_low (hl : ℓ ≤ n) (c : Fin ℓ → K) (i : Fin ℓ) :
    (cut n c).coeff (n-(i.val+1)) = c i := by
  rw [cut,finsetSum_coeff,Fintype.sum_eq_single i]
  · rw [coeff_C_mul_X_pow,if_pos rfl]
  intro j h
  rw [coeff_C_mul_X_pow,if_neg (by omega)]

def topChar (ℓ n : ℕ) (η : AddChar K[X] ℂ) : AddChar (Fin ℓ → K) ℂ where
  toFun c := η (cut n c)
  map_zero_eq_one' := by simp [cut]
  map_add_eq_mul' := by
    intros
    simp only [cut,Pi.add_apply,map_add,add_mul,sum_add_distrib,AddChar.map_add_eq_mul]

theorem topChar_apply (hn : 0 < n) (hl : ℓ ≤ n)
    (he : ∀ f : K[X], f.natDegree < n-ℓ → η f = 1) (f : K[X]) (hf : f.natDegree < n) :
    topChar ℓ n η (digits ℓ n f) = η f := by
  let g := cut n (digits ℓ n f)
  have hc (m) (hm : n-ℓ ≤ m) : (f-g).coeff m = 0 := by
    rw [coeff_sub,sub_eq_zero]
    by_cases hh : n ≤ m
    · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_le hh),cut_high hn _ hh]
    let i : Fin ℓ := ⟨n-m-1,by omega⟩
    have hi : n-(i.val+1) = m := by change n - (n-m-1+1) = m; omega
    have hh' := cut_low hl (digits ℓ n f) i
    simp only [digits,hi] at hh'
    exact hh'.symm
  have hη : η (f-g) = 1 := by
    by_cases h : f-g = 0
    · simp [h]
    exact he _ (lt_of_not_ge fun h' => leadingCoeff_ne_zero.mpr h (hc _ h'))
  change η g = _
  conv_rhs => rw [← sub_add_cancel f g,AddChar.map_add_eq_mul,hη,one_mul]

def headPhase (n : ℕ) (η : AddChar K[X] ℂ) (u : Head K ℓ) :=
  η (X^n) * topChar ℓ n η ((coordinates K ℓ).symm u)

theorem headPhase_norm [Fintype K] (n : ℕ) (η : AddChar K[X] ℂ) (u : Head K ℓ) :
    ‖headPhase n η u‖ = 1 := by
  rw [headPhase,norm_mul,polynomial_character_norm,AddChar.norm_apply,one_mul]

theorem headPhase_leading (hn : 0 < n) (hl : ℓ ≤ n)
    (he : ∀ f : K[X], f.natDegree < n-ℓ → η f = 1) {p : K[X]} (hp : p.Monic)
    (hd : p.natDegree = n) : headPhase n η (leading ℓ hp) = η p := by
  obtain ⟨g,hg,hg'⟩ := (show p.IsMonicOfDegree n from ⟨hd,hp⟩).exists_natDegree_lt hn.ne'
  have hc : (coordinates K ℓ).symm (leading ℓ hp) = digits ℓ n g := by
    apply (coordinates K ℓ).injective
    rw [Equiv.apply_symm_apply]
    symm
    apply encode_eq.mpr
    intro i
    simp only [digits,coeff_reverse,hd,revAt_le (show i.val+1 ≤ n by omega)]
    rw [hg,coeff_add,coeff_X_pow,if_neg (by omega),zero_add]
  rw [headPhase,hc,topChar_apply hn hl he g hg']
  conv_rhs => rw [hg,AddChar.map_add_eq_mul]

theorem headPhase_sum [Fintype K] (hn : 0 < n) (hl : ℓ ≤ n)
    (he : ∀ f : K[X], f.natDegree < n-ℓ → η f = 1) :
    ∑ u : Head K ℓ, headPhase n η u = (Fintype.card (Head K ℓ):ℂ) * phase n η := by
  have hh : topChar ℓ n η = 1 ↔ trivialOn (n-1) η := by
    constructor
    · intro h f hf
      rw [← topChar_apply hn hl he f (by omega),h,AddChar.one_apply]
    intro h
    ext c
    apply h (cut n c)
    exact natDegree_le_iff_coeff_eq_zero.mpr fun m hm => cut_high hn c (by omega)
  rw [← Equiv.sum_comp (coordinates K ℓ) (headPhase n η)]
  simp only [headPhase,Equiv.symm_apply_apply,← mul_sum,phase]
  split
  · next h => rw [AddChar.sum_eq_card_of_eq_one (hh.mpr h),Fintype.card_congr
      (coordinates K ℓ),mul_comm]
  next h => rw [AddChar.sum_eq_zero_of_ne_one (mt hh.mp h),mul_zero,mul_zero]

end
end FunctionFieldSarkozy.Paper.Hayes
