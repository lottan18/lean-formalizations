import Progressions.PSZMixRelVDC
import Progressions.PSZMixRank
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Relative weak mixing and polynomial recurrence

Bounded observables and conditional expectations for an abelian action
with an invariant sub-σ-algebra. The action need not be ergodic.
-/

open Filter Finset Polynomial MeasureTheory
open scoped Topology RealInnerProductSpace Classical
noncomputable section
namespace Progressions.PSZ.Mix.Rel

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
  {C B : ℝ}

def Bdd (μ : Measure Ω) (f : Ω → ℝ) (C : ℝ) := ∀ᵐ x ∂μ, |f x| ≤ C

def Good (μ : Measure Ω) (f : Ω → ℝ) := Measurable f ∧ ∃ C : ℝ, 1 ≤ C ∧ Bdd μ f C

lemma Bdd.mono (h : Bdd μ f C) (hle : C ≤ B) : Bdd μ f B :=
  Eventually.mono h fun _ hx => le_trans hx hle

lemma Bdd.mul (h : Bdd μ f C) (k : Bdd μ g B) : Bdd μ (f*g) (C*B) := by
  unfold Bdd at *
  filter_upwards [h,k] with x hx hy
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma Good.mul (h : Good μ f) (k : Good μ g) : Good μ (f*g) := by
  obtain ⟨hf,C,hC,h⟩ := h
  obtain ⟨hg,B,hB,k⟩ := k
  exact ⟨hf.mul hg, C*B, one_le_mul_of_one_le_of_one_le hC hB, h.mul k⟩

lemma Good.sub (h : Good μ f) (k : Good μ g) : Good μ (f-g) := by
  obtain ⟨hf,C,hC,h⟩ := h
  obtain ⟨hg,B,hB,k⟩ := k
  refine ⟨hf.sub hg, C+B, by linarith, ?_⟩
  unfold Bdd at *
  filter_upwards [h,k] with x hx hy
  exact (abs_sub _ _).trans (add_le_add hx hy)

lemma Good.one : Good μ (1 : Ω → ℝ) :=
  ⟨measurable_const,1,le_rfl,Eventually.of_forall fun _ => by simp⟩

lemma Good.prod {ι : Type*} {s : Finset ι} {F : ι → Ω → ℝ}
    (h : ∀ i ∈ s, Good μ (F i)) : Good μ (∏ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Good.one
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h _ (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Bdd.prod {ι : Type*} {s : Finset ι} {F : ι → Ω → ℝ}
    (h : ∀ i ∈ s, Bdd μ (F i) C) : Bdd μ (∏ i ∈ s, F i) (C^s.card) := by
  unfold Bdd at *
  have hk : ∀ᵐ x ∂μ, ∀ i ∈ s, |F i x| ≤ C := by rw [eventually_all_finset]; exact h
  filter_upwards [hk] with x hx
  rw [prod_apply,abs_prod,← prod_const]
  exact prod_le_prod (fun _ _ => abs_nonneg _) hx

lemma Good.uniform {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ}
    (h : ∀ i, Good μ (F i)) : ∃ C : ℝ, 1 ≤ C ∧ ∀ i ∈ s, Bdd μ (F i) C := by
  choose K hK hk using fun i => (h i).2
  have h0 i : 0 ≤ K i := zero_le_one.trans (hK i)
  refine ⟨1 + ∑ i ∈ s, K i, le_add_of_nonneg_right (sum_nonneg fun i _ => h0 i),
    fun i hi => (hk i).mono ?_⟩
  exact le_add_of_nonneg_of_le zero_le_one (single_le_sum (fun j _ => h0 j) hi)

/-- An abelian action and an invariant sub-σ-algebra. -/
structure System (R : Type) [CommRing R] (μ : Measure Ω) where
  move : R → Ω → Ω
  zero : ∀ x, move 0 x = x
  add : ∀ r s x, move (r+s) x = move r (move s x)
  inv : ∀ r, MeasurePreserving (move r) μ μ
  base : MeasurableSpace Ω
  le : base ≤ m
  stable : ∀ r, Measurable[base,base] (move r)

variable {R : Type} [CommRing R] (T : System R μ)

def System.act (r : R) : (Ω → ℝ) →+* (Ω → ℝ) where
  toFun f := f ∘ T.move r
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem act_apply (r : R) (f : Ω → ℝ) (x) :
    T.act r f x = f (T.move r x) := rfl

@[simp] theorem act_zero (f : Ω → ℝ) : T.act 0 f = f := by
  ext x; simp [T.zero]

theorem act_act (r s : R) (f : Ω → ℝ) : T.act r (T.act s f) = T.act (r+s) f := by
  ext x; simp only [act_apply,T.add,add_comm r s]

lemma Bdd.act (r : R) (h : Bdd μ f C) : Bdd μ (T.act r f) C :=
  (T.inv r).quasiMeasurePreserving.ae h

lemma Good.act (r : R) (h : Good μ f) : Good μ (T.act r f) := by
  obtain ⟨hf,C,hC,h⟩ := h
  exact ⟨hf.comp (T.inv r).measurable,C,hC,h.act T r⟩

def mean (μ : Measure Ω) (f : Ω → ℝ) := ∫ x, f x ∂μ

lemma mean_act (r : R) (h : Good μ f) : mean μ (T.act r f) = mean μ f := by
  have he := integral_map (μ:=μ) (T.inv r).measurable.aemeasurable
    (h.1.stronglyMeasurable.aestronglyMeasurable (μ:=μ.map (T.move r)))
  rw [(T.inv r).map_eq] at he
  exact he.symm

def l1 (μ : Measure Ω) (f : Ω → ℝ) := ∫ x, |f x| ∂μ

lemma l1_nonneg : 0 ≤ l1 μ f := integral_nonneg (fun _ => abs_nonneg _)

lemma l1_act (r : R) (h : Good μ f) : l1 μ (T.act r f) = l1 μ f := by
  apply mean_act T r (f:=fun x => |f x|)
  obtain ⟨hf,C,hC,h⟩ := h
  exact ⟨by simpa [Real.norm_eq_abs] using hf.norm,C,hC,by simpa [Bdd] using h⟩

variable [IsProbabilityMeasure μ]

lemma Good.lp (h : Good μ f) : MemLp f 2 μ := by
  obtain ⟨hf,C,_,h⟩ := h
  exact MemLp.of_bound hf.aestronglyMeasurable C (by simpa [Real.norm_eq_abs,Bdd] using h)

lemma Good.int (h : Good μ f) : Integrable f μ := h.lp.integrable (by norm_num)

def hilb (μ : Measure Ω) (f : Ω → ℝ) : Lp ℝ 2 μ :=
  if h : MemLp f 2 μ then h.toLp f else 0

theorem hilb_pair (hf : Good μ f) (hg : Good μ g) :
    ⟪hilb μ f,hilb μ g⟫ = mean μ (g*f) := by
  rw [hilb,hilb,dif_pos hf.lp,dif_pos hg.lp,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.lp.coeFn_toLp,hg.lp.coeFn_toLp] with x hx hy
  simp only [hx,hy,Real.inner_apply,Pi.mul_apply,mul_comm]

theorem hilb_sub (hf : Good μ f) (hg : Good μ g) :
    hilb μ (f-g) = hilb μ f - hilb μ g := by
  rw [hilb,hilb,hilb,dif_pos (hf.sub hg).lp,dif_pos hf.lp,dif_pos hg.lp]
  exact hf.lp.toLp_sub hg.lp

lemma hilb_bound (hf : Good μ f) (hc : 0 ≤ C) (h : Bdd μ f C) : ‖hilb μ f‖ ≤ C := by
  apply (sq_le_sq₀ (norm_nonneg _) hc).mp
  rw [← real_inner_self_eq_norm_sq,hilb_pair hf hf,pow_two]
  apply (le_abs_self _).trans
  simpa [mean,Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le_const (μ:=μ) (f:=f*f) (C:=C*C)
      (by simpa [Real.norm_eq_abs,Bdd] using h.mul h))

def System.proj (f : Ω → ℝ) := μ[f | T.base]

omit [IsProbabilityMeasure μ] in
lemma proj_meas (f : Ω → ℝ) : Measurable[T.base] (T.proj f) :=
  stronglyMeasurable_condExp.measurable

lemma Bdd.proj (hf : Good μ f) (h : Bdd μ f C) : Bdd μ (T.proj f) C := by
  have h₁ := condExp_mono (m:=T.base) hf.int (integrable_const C)
    (show f ≤ᵐ[μ] fun _ => C from Eventually.mono h fun _ hx => (abs_le.mp hx).2)
  have h₂ := condExp_mono (m:=T.base) (integrable_const (-C)) hf.int
    (show (fun _ => -C) ≤ᵐ[μ] f from Eventually.mono h fun _ hx => (abs_le.mp hx).1)
  rw [condExp_const T.le] at h₁ h₂
  unfold Bdd
  filter_upwards [h₁,h₂] with x hx hy
  exact abs_le.mpr ⟨hy,hx⟩

lemma Good.proj (hf : Good μ f) : Good μ (T.proj f) := by
  obtain ⟨C,hC,h⟩ := hf.2
  exact ⟨(proj_meas T _).mono T.le le_rfl,C,hC,h.proj T hf⟩

lemma proj_center (hf : Good μ f) : T.proj (f - T.proj f) =ᵐ[μ] 0 := by
  have he := condExp_sub hf.int (hf.proj T).int T.base
  rw [condExp_of_stronglyMeasurable T.le (proj_meas T f).stronglyMeasurable
    (hf.proj T).int] at he
  simpa only [System.proj,sub_self] using he

lemma mean_proj (hf : Good μ f) (hg : Good μ g) (hm : Measurable[T.base] g) :
    mean μ (f*g) = mean μ (T.proj f*g) := by
  rw [mean,← integral_condExp T.le]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hm.stronglyMeasurable
    (hf.mul hg).int hf.int)

end Progressions.PSZ.Mix.Rel
