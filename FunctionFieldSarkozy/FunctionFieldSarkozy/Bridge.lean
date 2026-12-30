import FunctionFieldSarkozy.TheoremOne
import FunctionFieldSarkozy.HayesGRH
import PaperLib.NumberTheory.FunctionField.HayesWeilRH

/-! Identify the Hayes congruence character and the exact L-polynomial
of the paper with the ones in PaperLib. -/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {r : K[X]} {ℓ : ℕ}

theorem digit_eq (f : K[X]) (j : ℕ) :
    f.reverse.coeff j = nextToLeadingCoeff f j := by
  rw [coeff_reverse,nextToLeadingCoeff_def]
  split
  case isTrue h => rw [revAt_le h]
  case isFalse h =>
    rw [revAt_eq_self_of_lt (lt_of_not_ge h)]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)

theorem congruent_dir (ν : AddChar (Classes r ℓ) ℂ) (f g : Polynomial.monics K)
    (h : hayesRel ℓ r f g) : dir ν f.val = dir ν g.val := by
  have hc := hayesRel_iff.mp h
  have hr : AdjoinRoot.mk r f.val = AdjoinRoot.mk r g.val := AdjoinRoot.mk_eq_mk.mpr hc.1
  have he : leading ℓ (mem_monics.mp f.property) = leading ℓ (mem_monics.mp g.property) := by
    apply top_eq.mpr
    intro i
    rw [digit_eq,digit_eq]
    exact hc.2 _ (by omega) (by omega)
  by_cases hu : IsUnit (AdjoinRoot.mk r f.val)
  · have hv : IsUnit (AdjoinRoot.mk r g.val) := hr ▸ hu
    rw [dir,dif_pos ⟨mem_monics.mp f.property,hu⟩,
      dir,dif_pos ⟨mem_monics.mp g.property,hv⟩]
    exact congrArg ν (Prod.ext (Additive.toMul.injective (Units.ext hr)) he)
  · have hv : ¬ IsUnit (AdjoinRoot.mk r g.val) := hr ▸ hu
    simp [dir,hu,hv]

def onMonics (ν : AddChar (Classes r ℓ) ℂ) : Polynomial.monics K →* ℂ where
  toFun f := dir ν f.val
  map_one' := dir_one ν
  map_mul' f g := dir_mul ν (mem_monics.mp f.property) (mem_monics.mp g.property)

def onClasses (ν : AddChar (Classes r ℓ) ℂ) : MonicModHayes K ℓ r →* ℂ :=
  (hayesCongr K ℓ r).lift (onMonics ν) (by
    intro f g h
    have he : hayesQuotMk ℓ r f = hayesQuotMk ℓ r g := by
      rw [hayesQuotMk_def]
      exact (Con.eq (c := hayesCongr K ℓ r)).mpr h
    exact congruent_dir ν f g (hayesQuotMk_eq_iff.mp he))

theorem onClasses_mk (ν : AddChar (Classes r ℓ) ℂ) (f : Polynomial.monics K) :
    onClasses ν (hayesQuotMk ℓ r f) = dir ν f.val := by
  rw [hayesQuotMk_def,onClasses]
  rfl

theorem unit_class (hr : r.Monic) (f : Polynomial.monics K)
    (hu : IsUnit (AdjoinRoot.mk r f.val)) : IsUnit (hayesQuotMk ℓ r f) := by
  rw [isUnit_hayesQuotMk_iff ℓ hr.ne_zero]
  obtain ⟨a,ha⟩ := AdjoinRoot.mk_surjective (hu.unit⁻¹).val
  have hinv : AdjoinRoot.mk r (a*f.val) = AdjoinRoot.mk r 1 := by
    rw [map_mul,ha,map_one]
    exact Units.inv_mul hu.unit
  obtain ⟨b,hb⟩ := AdjoinRoot.mk_eq_mk.mp hinv
  exact ⟨a,-b,by linear_combination hb⟩

def paperLibCharacter (hr : r.Monic) (ν : AddChar (Classes r ℓ) ℂ) : HayesCharacter K ℂ ℓ r where
  toMonoidHom := onClasses ν
  map_nonunit' := by
    intro c hn
    obtain ⟨f,rfl⟩ := hayesQuotMk_surjective ℓ r c
    change onClasses ν (hayesQuotMk ℓ r f) = 0
    rw [onClasses_mk,dir,dif_neg (fun h => hn (unit_class hr f h.2))]

theorem paperLibCharacter_mk (hr : r.Monic) (ν : AddChar (Classes r ℓ) ℂ)
    (f : Polynomial.monics K) :
    paperLibCharacter hr ν (hayesQuotMk ℓ r f) = dir ν f.val :=
  onClasses_mk ν f

theorem paperLibCharacter_ne (hr : r.Monic) {ν : AddChar (Classes r ℓ) ℂ}
    (hν : ν ≠ 1) : paperLibCharacter hr ν ≠ 1 := by
  intro ht
  apply hν
  ext x
  obtain ⟨v,hv⟩ := encode_bijective.surjective x.2
  obtain ⟨c,hc⟩ := (monicModHayesEquivProd ℓ hr.ne_zero).surjective (v,x.1.toMul.val)
  obtain ⟨f,rfl⟩ := hayesQuotMk_surjective ℓ r c
  rw [monicModHayesEquivProd_apply_mk] at hc
  have hf : f.val.Monic := mem_monics.mp f.property
  have hu : AdjoinRoot.mk r f.val = x.1.toMul.val := (Prod.mk.inj hc).2
  have hi : IsUnit (AdjoinRoot.mk r f.val) := by rw [hu]; exact x.1.toMul.isUnit
  have he : leading ℓ hf = x.2 := by
    rw [← hv]
    symm
    apply encode_eq.mpr
    intro i
    rw [digit_eq]
    exact (congrFun (Prod.mk.inj hc).1 i).symm
  have h : dir ν f.val = 1 := by
    rw [← paperLibCharacter_mk hr ν f,ht,MulChar.one_apply (unit_class hr f hi)]
  rw [dir,dif_pos ⟨hf,hi⟩] at h
  rw [AddChar.one_apply,← h]
  exact congrArg ν (Prod.ext (Additive.toMul.injective (Units.ext hu.symm)) he.symm)

variable [Fintype K]

theorem polys_eq (hr : r.Monic) (ν : AddChar (Classes r ℓ) ℂ) :
    L ν = hayesLPoly (paperLibCharacter hr ν) := by
  rw [L,hayesLPoly_def]
  refine sum_congr rfl fun n _ => ?_
  have hs : sift K n ∅ = monicPolysOfNatDegree K n := by
    ext f
    simp [mem_sift,mem_monicPolysOfNatDegree]
  have he : weight ν n ∅ = ∑ f ∈ monicPolysOfNatDegree K n, (paperLibCharacter hr ν).evalPoly f := by
    rw [weight,hs]
    refine sum_congr rfl fun f hf => ?_
    rw [HayesCharacter.evalPoly_of_monic _ ((mem_monicPolysOfNatDegree n).mp hf).1]
    exact (paperLibCharacter_mk hr ν ⟨f,((mem_monicPolysOfNatDegree n).mp hf).1⟩).symm
  rw [he]

theorem grh (K : Type*) [Field K] [Fintype K] : GRH K := by
  intro r hr ℓ ν hν z hz
  rw [polys_eq hr] at hz
  rcases PaperLib.Polynomial.norm_inv_root_hayesLPoly_eq_one_or_sqrt hr.ne_zero
      (paperLibCharacter_ne hr hν) hz with he|he
  · rw [he]
    exact Real.one_le_sqrt.mpr (by exact_mod_cast (Fintype.card_pos (α := K) : 1 ≤ _))
  · rw [he,Nat.card_eq_fintype_card]

end
end FunctionFieldSarkozy.Paper.Hayes

namespace FunctionFieldSarkozy
open Filter Paper
variable {K : Type*} [Field K] [Fintype K]

theorem theorem_1_upper (h : ringChar K ≠ 2) : Upper K :=
  theorem_1_upper_of_pollack_and_weil h (Hayes.pollack_of_grh (Hayes.grh K))
    (Hayes.weil22_of_grh (Hayes.grh K))

theorem theorem_1 (K : Type*) [Field K] [Fintype K] :
    Lower K ∧ (ringChar K ≠ 2 → Upper K) :=
  ⟨theorem_1_lower K,theorem_1_upper⟩

theorem theorem_1_upper_D_unconditional (h : ringChar K ≠ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (D K N:ℝ) ≤ C * (Fintype.card K : ℝ)^(((N:ℝ)+1)*(11/12+ε)) :=
  theorem_1_upper_D_of_grh h (Hayes.grh K) hε

end FunctionFieldSarkozy
