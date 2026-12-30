import Progressions.TerminalFormsSamples

/-! Stationary masses from the same forms estimate. The retained nodes
in the pivot's class are constant in y, but their differences still
depend on the previous PET parameters. -/
open Finset Polynomial PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes PrimeLattice
open scoped Classical
noncomputable section
namespace Progressions.Terminal.Forms
open PET Reference Progressions.Dual GCS
variable {ι : Type} {d N H k W n J K L U : ℕ} {P : Family d k}
    {t : Finset ι} {p : ι → Y d}

abbrev Stationary (t : Finset ι) (p : ι → Y d) (i : Fin d) (a : ι) :=
  ↥(fixedSet t (projected p i a))

def fixedList (n : ℕ) (t : Finset ι) (p : ι → Y d) (i : Fin d) (a : ι)
    (x : Stationary t p i a) (l : Fin d) :=
  prior n 0 0 ((projected p l a x.val).coeff 0)

theorem fixed_constant (hp : System n p) (i : Fin d) (a : ι)
    (x : Stationary t p i a) (l : Fin d) :
    projected p l a x.val = C ((projected p l a x.val).coeff 0) := by
  have hz := (mem_filter.mp x.property).2
  apply eq_C_of_natDegree_eq_zero
  exact ((hp x.val a).common l i).trans (Nat.eq_zero_of_le_zero (le_of_not_gt hz))

theorem fixed_varies (hs : Scoped n p) (hp : System n p) (hu : UniqueAt t p) (hb : Based p)
    (i : Fin d) (a : ι) {x y : Stationary t p i a} (hne : x ≠ y) (l : Fin d) (c : ℤ) :
    fixedList n t p i a x l - fixedList n t p i a y l ≠ MvPolynomial.C c := by
  intro he
  have he' := congrArg (MvPolynomial.rename (encode n 0 0)) he
  unfold fixedList at he'
  rw [map_sub,rename_prior,rename_prior,← coeff_map,← coeff_map,cut_project hs,
    cut_project hs,MvPolynomial.rename_C] at he'
  apply hu.varies hb (mem_filter.mp x.property).1 (mem_filter.mp y.property).1
    (fun h => hne (Subtype.ext h)) l c
  have hsub : projected p l y.val x.val =
      projected p l a x.val - projected p l a y.val := by
    simp [projected]
  rw [hsub,fixed_constant hp i a x,fixed_constant hp i a y,← map_sub,he']

theorem fixed_good (h : History P W n p) (hw : 1 < W) (hs : Scoped n p)
    (hn : n ≤ J) (hp : System n p) (hu : UniqueAt t p) (hb : Based p)
    (i : Fin d) (a : ι) (K : ℕ) :
    Rect.Good (commonPolynomialDegree P + 1) (W ^ power P J K) (fixedList n t p i a) :=
  ⟨fun x l => (h.coeff_bound hw hs hn 0 0 a x.val l 0).mono
    (by omega) (base_le hw P J K),fun _ _ hne => fixed_varies hs hp hu hb i a hne⟩

theorem fixed_eval (h : Params n H) (z : T 0 H) (y : Fin 0 → Fin H)
    (i : Fin d) (a : ι) (x : Stationary t p i a) :
    evalVec N h z y (fixedList n t p i a x) = pos N (p x.val - p a) h 0 := by
  funext l
  have hh := prior_draw h z y
  simp only [evalVec,fixedList,← RingHom.comp_apply,hh,projected,
    pos,evalY,map_zero,coeff_zero_eq_eval_zero]

variable [NeZero N] {ρ : Box d N → ℝ} {δ : ℝ}

theorem stationary_eq (n H : ℕ) (t : Finset ι) (p : ι → Y d) (i : Fin d) (a : ι) :
    stationaryMass n H t p i a ρ = rectAverage H H H (fixedList n t p i a) ρ := by
  unfold stationaryMass rectAverage
  rw [av_prod]
  simp_rw [fixed_eval]
  rw [average_const]
  refine congrArg average (funext fun h => ?_)
  rw [average_const]
  refine congrArg average (funext fun x => ?_)
  unfold fixedPart
  rw [← prod_coe_sort (fixedSet t (projected p i a))]

theorem stationary_small
    (hr : Rect.Condition (parameters J K) (count K) (commonPolynomialDegree P + 1)
      (W ^ power P J K) L U ρ δ)
    (hw : 1 < W) (hh : L ≤ H ∧ H ≤ U) (hn : n ≤ J) (ht : t.card ≤ K)
    (h : History P W n p) (hs : Scoped n p) (hp : System n p) (hu : UniqueAt t p)
    (hb : Based p) (i : Fin d) (a : ι) :
    |stationaryMass n H t p i a ρ - 1| ≤ δ := by
  rw [stationary_eq]
  apply rect_small hr hh hh hh (card_variables hn (Nat.zero_le _) (by decide)) _
    (fixed_good h hw hs hn hp hu hb i a K)
  rw [Fintype.card_coe]
  exact (card_filter_le _ _).trans (ht.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

end Progressions.Terminal.Forms
