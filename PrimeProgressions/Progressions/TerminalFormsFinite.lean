import Progressions.TerminalFormsExpr
import Progressions.PETAverage
import Mathlib.Algebra.MvPolynomial.Funext

/-! Nondegeneracy in precisely the finite variable set actually averaged.
The scope invariant applies to every coefficient, including the constant
term of each retained node. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Progressions.Terminal.Forms
open PET Progressions.Dual
variable {ι : Type} {d s j n : ℕ} {u t : Finset ι} {r : ι}
  {p : ι → Y d} {a : Fin s → ι}

def cut (n : ℕ) : R →+* R :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun k => if k < n then MvPolynomial.X k else 0

lemma cut_eq (h : Scoped n p) (x : ι) (i : Fin d) :
    (p x i).map (cut n) = p x i := by
  ext k : 1
  apply MvPolynomial.funext
  intro v
  let w := fun l => if l < n then v l else 0
  have he : (p x i).map (MvPolynomial.eval w) = (p x i).map (MvPolynomial.eval v) := by
    apply Polynomial.funext
    intro z
    have hs := h w v (fun l hl => if_pos hl) x i z
    unfold evalY at hs
    rw [← eval_map_apply,← eval_map_apply (p:=p x i) (f:=MvPolynomial.eval v)] at hs
    simpa using hs
  have hc : (MvPolynomial.eval v).comp (cut n) = MvPolynomial.eval w := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [cut]
    · intro l; by_cases hl : l < n <;> simp [cut,w,hl]
  rw [← coeff_map,← coeff_map,Polynomial.map_map,hc,he]

lemma cut_project (h : Scoped n p) (r x : ι) (i : Fin d) :
    (projected p i r x).map (cut n) = projected p i r x := by
  simp only [projected,Pi.sub_apply,Polynomial.map_sub,cut_eq h]

lemma map_expr {S L : Type} [CommRing S] [CommRing L] (p : ι → Y d) (r : ι) (a : Fin s → ι)
    (v : Slot ι s j) (i : Fin d) (f : R →+* S) (y : Fin j → S)
    (z : Fin s → Bool → S) (g : S →+* L) :
    g (expr p r a v i f y z) = expr p r a v i (g.comp f) (g ∘ y) (fun γ => g ∘ z γ) := by
  have he : g (loc v.copy y) = loc v.copy (g ∘ y) := by
    cases v.copy <;> simp [loc]
  simp only [expr,map_add,map_sum,map_mul,hom_eval₂,map_sub,he,RingHom.comp_apply,
    Function.comp_apply]

lemma expr_cut {S : Type} [CommRing S] (h : Scoped n p) (v : Slot ι s j) (i : Fin d)
    (f : R →+* S) (y : Fin j → S) (z : Fin s → Bool → S) :
    expr p r a v i (f.comp (cut n)) y z = expr p r a v i f y z := by
  have hc (γ : Fin s) : (f.comp (cut n)) (slope p r a γ i) = f (slope p r a γ i) := by
    rw [slope,RingHom.comp_apply,← coeff_map,cut_project h]
  simp only [expr,hc,eval₂_eq_eval_map,← Polynomial.map_map,cut_project h]

abbrev AllVars (n s j : ℕ) := Fin n ⊕ Variables s j
abbrev Full (n s j : ℕ) := MvPolynomial (AllVars n s j) ℤ

def prior (n s j : ℕ) : R →+* Full n s j :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun k =>
    if h : k < n then MvPolynomial.X (.inl ⟨k,h⟩) else 0)

def full (n : ℕ) (p : ι → Y d) (r : ι) (a : Fin s → ι) (v : Slot ι s j)
    (i : Fin d) : Full n s j :=
  expr p r a v i (prior n s j) (fun b => MvPolynomial.X (.inr (.inl b)))
    (fun γ w => MvPolynomial.X (.inr (.inr (γ,w))))

def unpack (n s j : ℕ) : Full n s j →+* FormRing s j :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (Sum.elim (fun k => MvPolynomial.C (MvPolynomial.X k.val)) MvPolynomial.X)

lemma unpack_full (h : Scoped n p) (r : ι) (a : Fin s → ι) (v : Slot ι s j) (i : Fin d) :
    unpack n s j (full n p r a v i) = form p r a v i := by
  have he : (unpack n s j).comp (prior n s j) = MvPolynomial.C.comp (cut n) := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [unpack,prior,cut]
    · intro k; by_cases hk : k < n <;> simp [unpack,prior,cut,hk]
  rw [full,map_expr,he,expr_cut h]
  simp only [form,unpack,Function.comp_def,MvPolynomial.eval₂Hom_X',Sum.elim_inr]

/-- The difference is not an integer constant as a polynomial in
the n old parameters, the j inner copies, and the 2s corner variables. -/
theorem full_varies (hu : TerminalData u t p r) (h : Scoped n p) (ha : ∀ γ, a γ ∈ u)
    {v w : Slot ι s j} (hv : Valid t r a v) (hw : Valid t r a w)
    (hne : v ≠ w) (i : Fin d) (c : ℤ) :
    full n p r a v i - full n p r a w i ≠ MvPolynomial.C c := by
  intro he
  have hx := congrArg (unpack n s j) he
  rw [map_sub,unpack_full h,unpack_full h,unpack,MvPolynomial.eval₂Hom_C] at hx
  exact varies hu ha hv hw hne i c hx

end Progressions.Terminal.Forms
