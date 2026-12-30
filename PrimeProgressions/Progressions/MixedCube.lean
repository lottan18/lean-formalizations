import Progressions.MixedCubeAux

/-! The two-test, two-scale case of the box orthogonality estimate.
Both tests are rerooted. Only the common origin carries the centered
majorant. The two axes carry the two bounded tuples. -/
open Finset PrimeLattice.IndependentBases PrimeLattice.BoxDuals
open PrimeLattice.CoherentDensification PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Dual
open GCS Forms Model

section Product
variable {G U W X Y : Type} [AddCommGroup G] [DecidableEq U] [DecidableEq W]
  [Fintype U] [Fintype W]

def mixedTuple (u : U) (v : W) (f : G → ℝ) (F : U → G → ℝ) (H : W → G → ℝ)
    (z : U × W) : G → ℝ :=
  if z.2 = v then (if z.1 = u then f else F z.1)
  else if z.1 = u then H z.2 else fun _ => 1

omit [AddCommGroup G] [Fintype U] [Fintype W] in
theorem mixedTuple_bound (u : U) (v : W) (f : G → ℝ) (F : U → G → ℝ) (H : W → G → ℝ)
    (hf : ∀ i, i ≠ u → ∀ x, |F i x| ≤ 1) (hh : ∀ j, j ≠ v → ∀ x, |H j x| ≤ 1)
    (z : U × W) (hz : z ≠ (u,v)) (x : G) : |mixedTuple u v f F H z x| ≤ 1 := by
  rcases z with ⟨i,j⟩
  by_cases hj : j = v
  · have hi : i ≠ u := fun h => hz (Prod.ext h hj)
    simpa [mixedTuple,hj,hi] using hf i hi x
  by_cases hi : i = u
  · simpa [mixedTuple,hj,hi] using hh j hj x
  simp [mixedTuple,hj,hi]

theorem mixedTuple_product (u : U) (v : W) (f : G → ℝ) (F : U → G → ℝ) (H : W → G → ℝ)
    (a : U → G) (b : W → G) (x : G) :
    (∏ z : U × W, mixedTuple u v f F H z (x + (a z.1 + b z.2 - (a u + b v)))) =
      f x * ((∏ i ∈ univ.erase u, F i (x + (a i - a u))) *
             ∏ j ∈ univ.erase v, H j (x + (b j - b v))) := by
  have hoff (i : U) (hi : i ≠ u) :
      (∏ j, mixedTuple u v f F H (i,j) (x + (a i + b j - (a u + b v)))) =
        F i (x + (a i - a u)) := by
    rw [prod_eq_single_of_mem v (mem_univ v)]
    · simp [mixedTuple,hi]
    · intro j _ hj
      simp [mixedTuple,hi,hj]
  have hon : (∏ j, mixedTuple u v f F H (u,j) (x + (a u + b j - (a u + b v)))) =
      f x * ∏ j ∈ univ.erase v, H j (x + (b j - b v)) := by
    rw [← mul_prod_erase univ _ (mem_univ v)]
    simp only [mixedTuple,↓reduceIte,sub_self,add_zero]
    congr 1
    apply prod_congr rfl
    intro j hj
    simp only [(mem_erase.mp hj).1,↓reduceIte]
    congr 1
    abel
  rw [Fintype.prod_prod_type,← mul_prod_erase univ _ (mem_univ u),hon]
  rw [prod_congr (s₁:=univ.erase u) rfl (fun i hi => hoff i (mem_erase.mp hi).1)]
  ring

variable [Fintype G] [Fintype X] [Fintype Y]
theorem mixedTuple_average (u : U) (v : W) (f : G → ℝ) (F : U → G → ℝ) (H : W → G → ℝ)
    (a : X → U → G) (b : Y → W → G) :
    average (fun x => f x * (rerootedDual a u F x * rerootedDual b v H x)) =
      cubeForm (fun p : X × Y => fun z : U × W => a p.1 z.1 + b p.2 z.2)
        (mixedTuple u v f F H) := by
  unfold rerootedDual cubeForm
  simp_rw [← GCS.av_mul]
  simp only [← average_const_mul]
  rw [average_comm]
  congr 1
  funext p
  rw [← average_rooted_cube_eq _ (u,v)]
  exact congrArg average (funext fun x => (mixedTuple_product u v f F H (a p.1) (b p.2) x).symm)

end Product

variable {s r M R d N : ℕ} [NeZero N] {A : Type}

theorem mixed_grouped [Fintype A] (q : A → Fin s → Box d N) (b : Fin r → Box d N)
    (f : Box d N → ℝ) (F : V s → Box d N → ℝ) (H : V r → Box d N → ℝ) :
    average (fun x => f x * (rerootedDual (allShifts M q) (root s) F x *
      rerootedDual (allShifts R (fun _ : Unit => b)) (root r) H x)) =
      cubeForm (mixedShift M R q b) (mixedTuple (root s) (root r) f F H) := by
  let b' := fun t : T r R => fun u : V r => offset b (val t u)
  have hb (x : Box d N) : rerootedDual (allShifts R (fun _ : Unit => b)) (root r) H x =
      rerootedDual b' (root r) H x := by
    unfold rerootedDual
    rw [average_prod_type]
    simp only [allShifts,shifts,average_const,b']
  simp_rw [hb]
  rw [mixedTuple_average]
  unfold cubeForm
  rw [← average_equiv (Equiv.prodAssoc A (T s M) (T r R))]
  rfl

variable [NeZero M] [NeZero R]

theorem mixed_product_bound (q : A → Fin s → Box d N) (b : Fin r → Box d N) (a : A)
    (f : Box d N → ℝ) (F : V s → Box d N → ℝ) (H : V r → Box d N → ℝ)
    (hf : ∀ i, i ≠ root s → ∀ x, |F i x| ≤ 1)
    (hh : ∀ j, j ≠ root r → ∀ x, |H j x| ≤ 1) :
    |cubeForm (mixedSlice M R q b a) (mixedTuple (root s) (root r) f F H)| ≤
      cubeNorm (mixedSlice M R q b a) f := by
  apply (mixed_gcs q b a _).trans
  rw [← mul_prod_erase _ _ (mem_univ (root s,root r)),
    show mixedTuple (root s) (root r) f F H (root s,root r) = f by simp [mixedTuple]]
  apply mul_le_of_le_one_right (cubeNorm_nonneg _ _)
  apply prod_le_one (fun _ _ => cubeNorm_nonneg _ _)
  intro z hz
  rw [← cubeNorm_one (mixedSlice M R q b a)]
  exact cubeNorm_mono_abs _ _ _
    (mixedTuple_bound (root s) (root r) f F H hf hh z (mem_erase.mp hz).1)

/-- Fixed-order mixed orthogonality. The two side lengths M and R are
independent positive integers, and there are exactly 2^(s+r) vertices. -/
theorem mixed_proposition_4_1 [Fintype A] [Nonempty A] [NeZero s]
    (q : A → Fin s → Box d N) (b : Fin r → Box d N) {nu : Box d N → ℝ}
    {η : ℝ} (hη : 0 < η)
    (hu : Uniform (mixedShift M R q b) nu (mixedSlack s r η)) :
    ∀ D ∈ tests M q, ∀ B ∈ tests R (fun _ : Unit => b),
      |bias nu (fun x => D x * B x)| ≤ η := by
  rintro D ⟨F,hf,rfl⟩ B ⟨H,hh,rfl⟩
  let f := fun x => nu x - 1
  let n := Fintype.card (V s × V r)
  have hn : 0 < n := Fintype.card_pos
  have hbound : average (fun a => cubeNorm (mixedSlice M R q b a) f ^ n) ≤ η^n := by
    apply (mixed_centered q b hu).trans
    unfold n mixedSlack
    rw [← mul_pow,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hmain := average_le_power_moment_root _
    (fun a => cubeNorm_nonneg (mixedSlice M R q b a) f) n hn _ hbound
  rw [Real.pow_rpow_inv_natCast hη.le hn.ne'] at hmain
  unfold bias corr
  rw [mass_eq_average,mixed_grouped,mixed_slices]
  apply (abs_average_le_average_abs _).trans
  exact (average_mono (fun a => mixed_product_bound q b a f F H hf hh)).trans hmain

end Progressions.Dual
