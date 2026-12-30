import FunctionFieldBourgain.ECAxis

/-! # The CRT count in Kuo–Liu–Zhao Lemma 2.2, first case
Tuple entries are polynomials of degree less than P. Each prime gives one
singularity restriction on their joint residue. -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Polynomial Finset
open scoped Classical
variable {F T J I : Type*} [Field F] [Fintype F] [Fintype T] [Fintype J] [Fintype I]
    {P : ℕ} {W : Finset F[X]}

def residueTuples (w : F[X]) (x : T → J → F[X]) :=
  univ.image (fun t => AdjoinRoot.mk w ∘ x t)

def totalModulus (W : Finset F[X]) := ∏ w ∈ W, w

omit [Fintype F] in
theorem product_monic (hm : ∀ w ∈ W, Monic w) :
    (totalModulus W).Monic := monic_prod_of_monic _ _ hm

omit [Fintype F] in
theorem product_dvd (hm : ∀ w ∈ W, Monic w) (hi : ∀ w ∈ W, Irreducible w)
    {z : F[X]} (hz : ∀ w ∈ W, w ∣ z) : totalModulus W ∣ z := by
  refine Finset.prod_dvd_of_coprime (fun u hu v hv hne => ?_) hz
  apply (hi u hu).coprime_iff_not_dvd.mpr
  intro hd
  exact hne (eq_of_monic_of_associated (hm u hu) (hm v hv)
    ((hi u hu).associated_of_dvd (hi v hv) hd))

omit [Fintype F] in
theorem recover (hm : ∀ w ∈ W, Monic w) (hi : ∀ w ∈ W, Irreducible w)
    {x y : F[X]} (h : x /ₘ totalModulus W = y /ₘ totalModulus W)
    (he : ∀ w ∈ W, AdjoinRoot.mk w x = AdjoinRoot.mk w y) : x = y := by
  have hM := product_monic hm
  have hd := product_dvd hm hi (fun w hw => AdjoinRoot.mk_eq_mk.mp (he w hw))
  have he' : x %ₘ totalModulus W = y %ₘ totalModulus W := by
    rw [← sub_eq_zero,← sub_modByMonic,(modByMonic_eq_zero_iff_dvd hM).mpr hd]
  exact (modByMonic_add_div x _).symm.trans
    ((congrArg₂ (· + ·) he' (congrArg (totalModulus W * ·) h)).trans (modByMonic_add_div y _))

theorem crt_count (hm : ∀ w ∈ W, Monic w) (hi : ∀ w ∈ W, Irreducible w)
    (hP : (totalModulus W).natDegree ≤ P) (x : T → J → F[X])
    (hx : Function.Injective x) (hB : ∀ t j, x t j ∈ ball F P) :
    Fintype.card T ≤ (Fintype.card F) ^ ((P-(totalModulus W).natDegree) * Fintype.card J) *
      ∏ w ∈ W, (residueTuples w x).card := by
  let R := totalModulus W
  let U := ↥(ball F (P-R.natDegree))
  let q (t : T) (j : J) : U :=
    ⟨x t j /ₘ R,mem_ball.mpr (div_bounds (product_monic hm) hP (mem_ball.mp (hB t j))).1⟩
  let e (t : T) (w : W) : ↥(residueTuples w.val x) :=
    ⟨AdjoinRoot.mk w.val ∘ x t,mem_image_of_mem _ (mem_univ t)⟩
  have hf : Function.Injective (fun t => (q t,e t)) := by
    intro a b he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    apply hx
    funext j
    exact recover hm hi (congrArg Subtype.val (congrFun h₁ j))
      (fun w hw => congrFun (congrArg Subtype.val (congrFun h₂ ⟨w,hw⟩)) j)
  refine (Fintype.card_le_of_injective _ hf).trans_eq ?_
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_pi]
  simp only [U,R,Fintype.card_coe,card_ball,pow_mul]
  rw [prod_coe_sort W (fun w => (residueTuples w x).card)]

end FunctionFieldBourgain.EC
