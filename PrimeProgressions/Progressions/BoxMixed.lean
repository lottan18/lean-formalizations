import Progressions.BoxForms

/-! The precise parameter identifications for (4.9), (4.16) and (4.22). -/

open Finset MvPolynomial PrimeLattice.IndependentBases
open scoped Classical
noncomputable section
namespace Progressions.BoxForms
open Rect Reference Progressions.Dual GCS
variable {s t d m N H M B L U D J K R : ℕ}
variable {I : Type} [Fintype I] [DecidableEq I]
variable {q : Slopes s d} {μ : Fin s → PET.Mon}
variable [NeZero N] {δ : ℝ} {ν : Box d N → ℝ}

abbrev Mix (m s r : ℕ) := Vars (Fin m) (Fin s ⊕ Fin r)

def mixedLen (H M L : ℕ) {r : ℕ} : Mix m s r → ℕ :=
  Sum.elim (fun _ => H) (fun x => Sum.elim (fun _ => M) (fun _ => L) x.1)

def mixEq (m s r H M L : ℕ) :
    (∀ i : Mix m s r, Fin (mixedLen H M L i)) ≃ (Fin m → Fin H) × T s M × T r L where
  toFun z := (fun i => z (.inl i),fun j b => z (.inr (.inl j,b)),fun j b => z (.inr (.inr j,b)))
  invFun x
    | .inl i => x.1 i
    | .inr (.inl j,b) => x.2.1 j b
    | .inr (.inr j,b) => x.2.2 j b
  left_inv z := by funext i; rcases i with i | ⟨j|j,b⟩ <;> rfl
  right_inv _ := rfl

def mixPolys (p : Fin s → Fin d → MvPolynomial (Fin m) ℤ) (q : Slopes s d)
    (μ : Fin s → PET.Mon) (t : ℕ) : (Fin s ⊕ Fin (s*t)) → Fin d → MvPolynomial (Fin m) ℤ :=
  Sum.elim p (fun j i => C (repeated t q μ j i))

theorem mixed (h : Rect.Condition J K (m+1) R H.sqrt U ν δ) (hq : Eligible m B q)
    (hμ : Selection q μ) (h1 : H ≤ M) (h2 : M ≤ U)
    (hj : m + (s+s*t)*2 ≤ J) (hk : 2^s * 2^(s*t) ≤ K) (hr : (s+s*t)*B ≤ R) :
    Forms.Uniform (mixedShift M H.sqrt (variableBox N H m q) (fixedBox N t q μ)) ν δ := by
  obtain ⟨p,he,hp,hn⟩ := restrict_parameters hq
  have hb (j) (i) : Bound m B (mixPolys p q μ t j i) := by
    cases j with
    | inl j => exact hp j i
    | inr j => exact Bound.C (hq.small _ _ _)
  have hn' (j) (i) : mixPolys p q μ t j i ≠ 0 := by
    cases j with
    | inl j => exact hn j i
    | inr j => exact C_ne_zero.mpr (hμ.ne j i)
  have hl := Nat.sqrt_le_self H
  refine apply_box h hb hn' (Equiv.sumArrowEquivProdArrow (Fin s) (Fin (s*t)) Bool).symm
    (Equiv.injective _) (mixedLen H M H.sqrt) ?_ ?_ ?_ ?_ _ (mixEq _ _ _ _ _ _) ?_
  · rintro (i|⟨j|j,b⟩)
    · exact ⟨hl,h1.trans h2⟩
    · exact ⟨hl.trans h1,h2⟩
    · exact ⟨le_rfl,hl.trans (h1.trans h2)⟩
  · simpa using hj
  · simpa [V,Bits] using hk
  · simpa using hr
  intro z v i
  rw [mixedShift,Pi.add_apply,Fintype.sum_sum_type]
  simp only [shifts,offset,Finset.sum_apply,Pi.smul_apply,variableBox,fixedBox,
    ← he,restrict_eval,mixPolys,Sum.elim_inl,Sum.elim_inr,eval_C]
  rfl


abbrev Group (I : Type) (m s : ℕ) := Vars (I × Fin m) (I × Fin s)

def groupLen (H M : ℕ) : Group I m s → ℕ :=
  Sum.elim (fun _ => H) (fun _ => M)

def groupEq (I : Type) (m s H M : ℕ) :
    (∀ i : Group I m s, Fin (groupLen H M i)) ≃ (I → (Fin m → Fin H) × T s M) where
  toFun z a := (fun i => z (.inl (a,i)),fun j b => z (.inr ((a,j),b)))
  invFun x
    | .inl (a,i) => (x a).1 i
    | .inr ((a,j),b) => (x a).2 j b
  left_inv z := by funext i; rcases i with i | ⟨j,b⟩ <;> rfl
  right_inv _ := rfl

def groupPolys (I : Type) (p : Fin s → Fin d → MvPolynomial (Fin m) ℤ)
    (j : I × Fin s) (i : Fin d) := rename (Prod.mk j.1) (p j.2 i)

theorem grouped (h : Rect.Condition J K (m+1) R H.sqrt U ν δ) (hq : Eligible m B q)
    (h1 : H ≤ M) (h2 : M ≤ U) (hi : Fintype.card I ≤ 4)
    (hj : 4*m + (4*s)*2 ≤ J) (hk : (2^s)^4 ≤ K) (hr : 4*s*B ≤ R) :
    Forms.Uniform (Axis.groupShift (I:=I) (allShifts M (variableBox N H m q))) ν δ := by
  obtain ⟨p,he,hp,hn⟩ := restrict_parameters hq
  have inj (a : I) : Function.Injective (Prod.mk a : Fin m → I × Fin m) :=
    fun _ _ h => congrArg Prod.snd h
  have hb (j : I × Fin s) (i) : Bound m B (groupPolys I p j i) :=
    (hp j.2 i).rename (inj j.1)
  have hn' (j : I × Fin s) (i) : groupPolys I p j i ≠ 0 := by
    intro hh
    exact hn j.2 i (rename_injective _ (inj j.1) (hh.trans (map_zero _).symm))
  have hl := Nat.sqrt_le_self H
  refine apply_box h hb hn' (Equiv.curry I (Fin s) Bool).symm
    (Equiv.injective _) (groupLen H M) ?_ ?_ ?_ ?_ _ (groupEq _ _ _ _ _) ?_
  · rintro (i|j)
    · exact ⟨hl,h1.trans h2⟩
    · exact ⟨hl.trans h1,h2⟩
  · simp only [Fintype.card_prod,Fintype.card_fin]
    exact le_trans (by gcongr) hj
  · simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact le_trans (Nat.pow_le_pow_right (by positivity) hi) hk
  · simp only [Fintype.card_prod,Fintype.card_fin]
    exact le_trans (by gcongr) hr
  intro z v i
  rw [Axis.groupShift,Finset.sum_apply,Fintype.sum_prod_type]
  simp only [allShifts,shifts,offset,Finset.sum_apply,Pi.smul_apply,variableBox,
    ← he,restrict_eval,groupPolys]
  simp only [eval_rename]
  rfl

end Progressions.BoxForms
