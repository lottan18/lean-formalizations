import Progressions.TerminalForms

/-! The terminal moment lists, over the polynomial ring R of the
previous PET parameters. The inner averages have distinct y variables
and share the same 2s corner variables. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Progressions.Terminal.Forms
open PET Progressions.Dual
variable {ι : Type} {d s j : ℕ} {u t : Finset ι} {r : ι}
  {p : ι → Y d} {a : Fin s → ι}

/-- A common representation of root, face and retained factors.
The root has no inner copy. -/
@[ext] structure Slot (ι : Type) (s j : ℕ) where
  node : ι
  copy : Option (Fin j)
  bits : V s

structure Valid (t : Finset ι) (r : ι) (a : Fin s → ι) (v : Slot ι s j) : Prop where
  mem : v.node ∈ t
  root : v.node = r ↔ v.copy = none
  face : ∀ γ, v.node = a γ → v.bits γ = false

abbrev Variables (s j : ℕ) := Fin j ⊕ (Fin s × Bool)
abbrev FormRing (s j : ℕ) := MvPolynomial (Variables s j) R

def loc {S : Type} [CommRing S] (c : Option (Fin j)) (y : Fin j → S) :=
  c.elim 0 y

def slope (p : ι → Y d) (r : ι) (a : Fin s → ι) (γ : Fin s) (i : Fin d) :=
  (projected p i r (a γ)).coeff 1

/-- All three families have the same expression before the cancellation
of the missing coordinate of each active face. -/
def expr {S : Type} [CommRing S] (p : ι → Y d) (r : ι) (a : Fin s → ι)
    (v : Slot ι s j) (i : Fin d) (f : R →+* S) (y : Fin j → S)
    (z : Fin s → Bool → S) : S :=
  (∑ γ, f (slope p r a γ i) * z γ (v.bits γ)) +
    (projected p i r v.node).eval₂ f (loc v.copy y - ∑ γ, z γ (v.bits γ))

def form (p : ι → Y d) (r : ι) (a : Fin s → ι) (v : Slot ι s j) (i : Fin d) :
    FormRing s j :=
  expr p r a v i MvPolynomial.C (fun b => MvPolynomial.X (.inl b))
    (fun γ w => MvPolynomial.X (.inr (γ,w)))

def substitute {S : Type} [CommRing S] (f : R →+* S) (y : Fin j → S)
    (z : Fin s → Bool → S) : FormRing s j →+* S :=
  MvPolynomial.eval₂Hom f (Sum.elim y (Function.uncurry z))

lemma form_subst {S : Type} [CommRing S] (p : ι → Y d) (r : ι) (a : Fin s → ι)
    (v : Slot ι s j) (i : Fin d) (f : R →+* S) (y : Fin j → S)
    (z : Fin s → Bool → S) :
    substitute f y z (form p r a v i) = expr p r a v i f y z := by
  have he : (substitute f y z).comp MvPolynomial.C = f :=
    RingHom.ext fun x => MvPolynomial.eval₂Hom_C _ _ _
  have hz (γ : Fin s) (w : Bool) :
      substitute f y z (MvPolynomial.X (.inr (γ,w))) = z γ w := by
    simp [substitute]
  have hy : substitute f y z (loc v.copy (fun b => MvPolynomial.X (.inl b))) =
      loc v.copy y := by
    cases v.copy <;> simp [substitute,loc]
  have hc (x : R) : substitute f y z (MvPolynomial.C x) = f x :=
    MvPolynomial.eval₂Hom_C _ _ _
  simp only [form,expr,map_add,map_sum,map_mul,hz,hc,hom_eval₂,he,map_sub,hy]

variable {v w : Slot ι s j}

/-- Setting all corner variables to zero and all inner copies to the
same indeterminate recovers the original retained polynomial. -/
lemma recover (hv : Valid t r a v) (p : ι → Y d) (i : Fin d) :
    substitute C (fun _ => X) (fun _ _ => 0) (form p r a v i) =
      projected p i r v.node := by
  rw [form_subst]
  simp only [expr,mul_zero,sum_const_zero,sub_zero,zero_add]
  cases h : v.copy with
  | none => simp [projected,hv.root.mpr h]
  | some b => exact eval₂_C_X

lemma node_eq (hu : TerminalData u t p r) (hv : Valid t r a v) (hw : Valid t r a w)
    (i : Fin d) (c : ℤ)
    (h : form p r a v i - form p r a w i = MvPolynomial.C (MvPolynomial.C c)) :
    v.node = w.node := by
  have he := congrArg (substitute C (fun _ => X) (fun _ _ => 0)) h
  rw [map_sub,recover hv,recover hw,projected,projected,← Pi.sub_apply,
    sub_sub_sub_cancel_right] at he
  by_contra hne
  exact hu.unique.varies hu.based hv.mem hw.mem hne i c
    (he.trans (MvPolynomial.eval₂Hom_C _ _ _))

lemma zero_constant (hv : Valid t r a v) (hw : Valid t r a w)
    (p : ι → Y d) (i : Fin d) (c : ℤ) (hn : v.node = w.node)
    (h : form p r a v i - form p r a w i = MvPolynomial.C (MvPolynomial.C c)) :
    form p r a v i = form p r a w i := by
  have he := congrArg (substitute C (fun _ => X) (fun _ _ => 0)) h
  rw [map_sub,recover hv,recover hw,hn,sub_self,substitute,MvPolynomial.eval₂Hom_C] at he
  have hz := C_injective (he.symm.trans (map_zero _).symm)
  apply sub_eq_zero.mp
  rw [h,hz,map_zero]

lemma positive (hu : TerminalData u t p r) (hv : Valid t r a v)
    (i : Fin d) (hn : v.node ≠ r) : 0 < (projected p i r v.node).natDegree := by
  by_cases ha : v.node ∈ u
  · by_contra! h0
    exact hn (hu.slopes i ha hu.root (by
      dsimp only
      rw [coeff_eq_zero_of_natDegree_lt (show (projected p i r v.node).natDegree < 1 by omega)]
      simp [projected]))
  exact zero_lt_one.trans (hu.nonlinear v.node hv.mem ha i)

lemma copy_eq (hu : TerminalData u t p r) (hv : Valid t r a v) (hw : Valid t r a w)
    (i : Fin d) (hn : v.node = w.node) (h : form p r a v i = form p r a w i) :
    v.copy = w.copy := by
  by_cases hr : v.node = r
  · exact (hv.root.mp hr).trans (hw.root.mp (hn ▸ hr)).symm
  have hv' : v.copy ≠ none := mt hv.root.mpr hr
  have hw' : w.copy ≠ none := mt hw.root.mpr (hn ▸ hr)
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hv'
  obtain ⟨b',hb'⟩ := Option.ne_none_iff_exists'.mp hw'
  by_contra hne
  have hne' : b' ≠ b := by rintro rfl; exact hne (hb.trans hb'.symm)
  let y (q : Fin j) : Polynomial R := if q = b then X else 0
  have he := congrArg (substitute C y (fun _ _ => 0)) h
  rw [form_subst,form_subst] at he
  simp [expr,hb,hb',loc,y,hne',← hn,eval₂_at_zero] at he
  have hp := positive hu hv i hr
  rw [he,natDegree_C] at hp
  exact lt_irrefl _ hp


def isolate (γ : Fin s) (b : Bool) (k : Fin s) (w : Bool) : Polynomial R :=
  if k = γ then if w = b then X else 0 else 0

lemma isolate_eq (hv : Valid t r a v) (p : ι → Y d) (i : Fin d) (γ : Fin s) (b : Bool) :
    substitute C (fun _ => X) (isolate γ b) (form p r a v i) =
      if v.bits γ = b then C (slope p r a γ i) * X +
        C ((projected p i r v.node).coeff 0) else projected p i r v.node := by
  rw [form_subst]
  simp only [expr,isolate,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  by_cases hb : v.bits γ = b
  · cases h : v.copy with
    | none => simp [hb,hv.root.mpr h,projected]
    | some b => simp [hb,loc,eval₂_at_zero]
  · cases h : v.copy with
    | none => simp [hb,hv.root.mpr h,projected]
    | some b => simp [hb,loc]

/-- A single differing corner coordinate detects an inactive polynomial
by its degree and detects an active one by its slope. -/
lemma bits_eq (hu : TerminalData u t p r) (hv : Valid t r a v) (hw : Valid t r a w)
    (ha : ∀ γ, a γ ∈ u) (i : Fin d) (hn : v.node = w.node)
    (h : form p r a v i = form p r a w i) : v.bits = w.bits := by
  funext γ
  by_contra hne
  have he := congrArg (substitute C (fun _ => X) (isolate γ (v.bits γ))) h
  rw [isolate_eq hv,isolate_eq hw,if_pos rfl,if_neg (Ne.symm hne),← hn] at he
  have hlin : (projected p i r v.node).natDegree ≤ 1 := by
    rw [← he]
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_mul_le).trans (by simp)) (by simp)
  have hmem : v.node ∈ u := by
    by_contra hno
    exact (hu.nonlinear v.node hv.mem hno i).not_ge hlin
  have heq : v.node = a γ := by
    apply hu.slopes i hmem (ha γ)
    dsimp only
    rw [← he]
    simp [slope]
  exact hne ((hv.face γ heq).trans (hw.face γ (hn.symm.trans heq)).symm)

/-- Nondegeneracy of the entire moment list in each coordinate,
including pairs of factors from different inner copies. -/
theorem varies (hu : TerminalData u t p r) (ha : ∀ γ, a γ ∈ u)
    (hv : Valid t r a v) (hw : Valid t r a w) (hne : v ≠ w) (i : Fin d) (c : ℤ) :
    form p r a v i - form p r a w i ≠ MvPolynomial.C (MvPolynomial.C c) := by
  intro he
  have hn := node_eq hu hv hw i c he
  have hf := zero_constant hv hw p i c hn he
  have hc := copy_eq hu hv hw i hn hf
  have hb := bits_eq hu hv hw ha i hn hf
  exact hne (Slot.ext hn hc hb)

end Progressions.Terminal.Forms
