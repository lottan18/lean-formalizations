import Progressions.TerminalFormsPrior
import Progressions.Inputs

/-! Polynomial systems in the mixed and repeated boxes of §4.
The two samples along each direction are independent variables.
A single changed bit distinguishes two different vertices in
every coordinate, even when the directions are repeated. -/

open Finset MvPolynomial PrimeLattice.IndependentBases
open scoped Classical
noncomputable section
namespace Progressions.BoxForms
open Rect Reference Progressions.Dual GCS
variable {s t d m N H M B L U D J K : ℕ}
variable {α I σ A : Type} [Fintype I] [Fintype σ] [DecidableEq σ]
variable {q : Slopes s d}

theorem restrict_parameters (hq : Eligible m B q) :
    ∃ p : Fin s → Fin d → MvPolynomial (Fin m) ℤ,
      (∀ j i, rename Fin.val (p j i) = q j i) ∧
      (∀ j i, Bound m B (p j i)) ∧ (∀ j i, p j i ≠ 0) := by
  have hex (j : Fin s) (i : Fin d) : ∃ p : MvPolynomial (Fin m) ℤ,
      rename Fin.val p = q j i := by
    apply exists_rename_eq_of_vars_subset_range _ _ Fin.val_injective
    intro l hl
    obtain ⟨a,ha,hl⟩ := (mem_vars_iff_mem_support l).mp hl
    have ht := (hq.good j i a (mem_support_iff.mp ha)).1 l (Finsupp.mem_support_iff.mp hl)
    exact ⟨⟨l,ht.1⟩,rfl⟩
  choose p hp using hex
  refine ⟨p,hp,fun j i => ?_,fun j i he => hq.ne j i (by rw [← hp,he,map_zero])⟩
  apply Bound.of_rename Fin.val_injective
  rw [hp]
  exact ⟨(hq.good j).degree i,hq.small j i⟩

lemma restrict_eval (p : MvPolynomial (Fin m) ℤ) (x : Fin m → Fin H) :
    eval (Reference.sample x) (rename Fin.val p) =
      eval (fun j => (x j).val + (1:ℤ)) p := by
  rw [eval_rename]
  congr 2
  funext j
  simp [Reference.sample]

abbrev Vars (σ I : Type) := σ ⊕ (I × Bool)

def poly (p : I → Fin d → MvPolynomial σ ℤ) (bits : α → I → Bool)
    (v : α) (i : Fin d) : MvPolynomial (Vars σ I) ℤ :=
  ∑ j, rename Sum.inl (p j i) * X (Sum.inr (j,bits v j))

def test (z : I → Bool → MvPolynomial σ ℤ) :
    MvPolynomial (Vars σ I) ℤ →+* MvPolynomial σ ℤ :=
  eval₂Hom C (Sum.elim X (Function.uncurry z))

omit [Fintype σ] [DecidableEq σ] in
lemma test_poly (p : I → Fin d → MvPolynomial σ ℤ) (bits : α → I → Bool)
    (v : α) (i : Fin d) (z : I → Bool → MvPolynomial σ ℤ) :
    test z (poly p bits v i) = ∑ j, p j i * z j (bits v j) := by
  have he : eval₂Hom (C : ℤ →+* MvPolynomial σ ℤ) X = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  simp only [test,poly,map_sum,map_mul,eval₂Hom_rename,eval₂Hom_X',Function.comp_def,
    Sum.elim_inl,Sum.elim_inr,he,RingHom.id_apply,Function.uncurry]

omit [Fintype σ] [DecidableEq σ] in
theorem regular (p : I → Fin d → MvPolynomial σ ℤ) (bits : α → I → Bool)
    (hb : Function.Injective bits) (hp : ∀ j i, Bound D B (p j i)) (hne : ∀ j i, p j i ≠ 0) :
    Rect.Good (D+1) (Fintype.card I*B) (poly p bits) := by
  refine ⟨fun v i => ?_,?_⟩
  · unfold poly
    simpa only [card_univ] using Bound.sum (s:=univ) (fun j _ =>
      ((hp j i).rename (Sum.inl_injective (β:=I × Bool))).mul_X (.inr (j,bits v j)))
  intro v w hne' i c he
  obtain ⟨l,hl⟩ := Function.ne_iff.mp (show bits v ≠ bits w from fun h => hne' (hb h))
  let z : I → Bool → MvPolynomial σ ℤ :=
    fun j b => if j = l ∧ b = bits v l then 1 else 0
  have h0 := congrArg (test (σ:=σ) (I:=I) (fun _ _ => 0)) he
  simp only [map_sub,test_poly,mul_zero,sum_const_zero,sub_zero] at h0
  have hc : (0 : MvPolynomial σ ℤ) = C c := by simpa [test] using h0
  have h := congrArg (test z) he
  rw [map_sub,test_poly,test_poly] at h
  have hz (u : α) : (∑ j, p j i * z j (bits u j)) = p l i * z l (bits u l) := by
    rw [sum_eq_single_of_mem l (mem_univ l)]
    intro j _ hj
    simp [z,hj]
  rw [hz,hz] at h
  apply hne l i
  exact (show p l i = C c by simpa [test,z,Ne.symm hl] using h).trans hc.symm

variable [NeZero N] [Fintype α] [Fintype A] [DecidableEq I] {δ : ℝ} {ν : Box d N → ℝ}

theorem apply_box {R : ℕ} {p : I → Fin d → MvPolynomial σ ℤ}
    (h : Rect.Condition J K (D+1) R L U ν δ)
    (hp : ∀ j i, Bound D B (p j i)) (hne : ∀ j i, p j i ≠ 0)
    (bits : α → I → Bool) (hb : Function.Injective bits)
    (len : Vars σ I → ℕ) (hl : ∀ i, L ≤ len i ∧ len i ≤ U)
    (hj : Fintype.card σ + Fintype.card I*2 ≤ J)
    (hk : Fintype.card α ≤ K) (hr : Fintype.card I * B ≤ R)
    (a : A → α → Box d N) (e : (∀ i, Fin (len i)) ≃ A)
    (he : ∀ z v i, a (e z) v i =
      ∑ j, ((z (.inr (j,bits v j))).val + 1) •
        (eval (fun u => Rect.sample len z (.inl u)) (p j i) : ZMod N)) :
    Forms.Uniform a ν δ := by
  have hg := regular p bits hb hp hne
  have hj' : Fintype.card (Vars σ I) ≤ J := by simpa [Vars] using hj
  have hh := h hj' hk len hl (poly p bits)
    ⟨fun v i => (hg.bound v i).mono le_rfl hr,hg.varies⟩
  have ha (z : ∀ i, Fin (len i)) (v : α) :
      a (e z) v = Rect.shift N len (poly p bits) z v := by
    funext i
    rw [he]
    simp only [Rect.shift,poly,map_sum,map_mul,eval_rename,eval_X,Int.cast_sum,Int.cast_mul]
    apply sum_congr rfl
    intro j _
    simp [Rect.sample,nsmul_eq_mul,Function.comp_def,mul_comm]
  intro S
  unfold Forms.subproduct
  rw [← average_equiv e]
  simp only [ha]
  exact hh S

end Progressions.BoxForms
