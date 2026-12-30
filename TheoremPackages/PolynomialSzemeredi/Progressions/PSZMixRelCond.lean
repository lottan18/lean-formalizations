import Progressions.PSZMixRelPET

open Filter Finset Polynomial MeasureTheory
open scoped Topology RealInnerProductSpace Classical
noncomputable section
namespace Progressions.PSZ.Mix.Rel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {R : Type} [CommRing R] (T : System R μ) {D : ℕ}


variable [IsProbabilityMeasure μ]


/-- The sign of the conditional error is an admissible weight. -/
def signWeight (f : Ω → ℝ) := fun x => if 0 ≤ f x then (1:ℝ) else -1

omit [IsProbabilityMeasure μ] in
lemma sign_weight {f : Ω → ℝ} (hm : Measurable[T.base] f) : Weight T (signWeight f) := by
  refine ⟨Measurable.ite (measurableSet_le measurable_const hm) measurable_const measurable_const,
    Eventually.of_forall fun x => ?_⟩
  unfold signWeight
  split <;> simp

omit [IsProbabilityMeasure μ] in
lemma sign_mean (f : Ω → ℝ) : mean μ (signWeight f * f) = l1 μ f := by
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change signWeight f x * f x = |f x|
  rw [signWeight]
  split
  · rename_i h; rw [one_mul,abs_of_nonneg h]
  · rename_i h; rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]

lemma mean_sub {f g : Ω → ℝ} (hf : Good μ f) (hg : Good μ g) :
    mean μ (f-g) = mean μ f - mean μ g := integral_sub hf.int hg.int

/-- The conditional expectation commutes with each transformation. -/
theorem proj_act {f : Ω → ℝ} (hf : Good μ f) (r : R) :
    T.act r (T.proj f) =ᵐ[μ] T.proj (T.act r f) := by
  let d := T.act r (T.proj f) - T.proj (T.act r f)
  have hd : Good μ d := ((hf.proj T).act T r).sub ((hf.act T r).proj T)
  let w := signWeight d
  have hw : Weight T w :=
    sign_weight T (((proj_meas T f).comp (T.stable r)).sub (proj_meas T _))
  have eq (g : Ω → ℝ) (hg : Good μ g) :
      mean μ (w * T.act r g) = mean μ (g * T.act (-r) w) := by
    rw [← mean_act T (-r) (hw.good.mul (hg.act T r)),
      map_mul,act_act,neg_add_cancel,act_zero,mul_comm]
  have h0 : l1 μ d = 0 := by
    rw [← sign_mean,show signWeight d = w from rfl]
    unfold d
    rw [mul_sub,mean_sub (hw.good.mul ((hf.proj T).act T r))
      (hw.good.mul ((hf.act T r).proj T))]
    change mean μ (w * T.act r (T.proj f)) - mean μ (w * T.proj (T.act r f)) = 0
    rw [eq _ (hf.proj T),← mean_proj T hf (hw.act (-r)).good (hw.act (-r)).1,
      ← eq f hf,mul_comm w (T.proj _),← mean_proj T (hf.act T r) hw.good hw.1,mul_comm,sub_self]
  have he := (integral_eq_zero_iff_of_nonneg (f:=fun x => |d x|)
    (fun x => abs_nonneg _) hd.int.abs).mp h0
  filter_upwards [he] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

variable (s : Finset R[X]) (f : R[X] → Ω → ℝ)

omit [IsProbabilityMeasure μ] in
lemma proper_erase (hs : ∀ p ∈ s, p.eval 0 = 0) :
    proper (s.erase 0) (∑ p ∈ s, p.natDegree) := by
  intro p hp
  obtain ⟨hne,hp'⟩ := mem_erase.mp hp
  have hz : p.coeff 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero p).trans (hs _ hp')
  refine ⟨hz,Nat.pos_of_ne_zero (fun h => hne ?_), single_le_sum (f:=natDegree) (fun _ _ =>
    Nat.zero_le _) hp'⟩
  rw [eq_C_of_natDegree_eq_zero h,hz,map_zero]

variable [IsAddTorsionFree R]

/-- The zero polynomial, when present, is treated as the test observable. -/
theorem weighted_pet (hT : WeakMix T) (hs : ∀ p ∈ s, p.eval 0 = 0)
    (hf : ∀ p, Good μ (f p)) {w : ℕ → Ω → ℝ} (hw : ∀ n, Weight T (w n)) :
    Tendsto (fun N => av N (fun n => mean μ (w n * family T s f n)) -
      av N (fun n => mean μ (w n * family T s (T.proj ∘ f) n))) atTop (𝓝 0) := by
  have h := relative_pet T _ hT (proper_erase s hs)
  by_cases hz : 0 ∈ s
  · have eq (F : R[X] → Ω → ℝ) (n : ℕ) : w n * family T s F n =
        F 0 * (w n * family T (s.erase 0) F n) := by
      unfold family
      rw [← mul_prod_erase _ _ hz,eval_zero,act_zero,mul_left_comm]
    simp_rw [eq]
    exact h.scalar hf hw (hf 0)
  · rw [erase_eq_of_notMem hz] at h
    have h1 : T.proj (1 : Ω → ℝ) = 1 := condExp_const T.le (1 : ℝ)
    simpa only [h1,one_mul] using h.scalar hf hw Good.one

/-- The mean L¹ norm of the conditional mixing error tends to zero.
The test weights in the PET induction let us take the absolute value
inside the conditional integrals without passing to a relative product. -/
theorem conditional_pet (hT : WeakMix T) (hs : ∀ p ∈ s, p.eval 0 = 0)
    (hf : ∀ p, Good μ (f p)) :
    Tendsto (fun N => av N (fun n =>
      l1 μ (T.proj (family T s f n) - family T s (T.proj ∘ f) n))) atTop (𝓝 0) := by
  let d (n : ℕ) := T.proj (family T s f n) - family T s (T.proj ∘ f) n
  let w (n : ℕ) := signWeight (d n)
  have hw (n) : Weight T (w n) :=
    sign_weight T ((proj_meas T _).sub
      (family_base T (f:=T.proj ∘ f) (fun _ => proj_meas T _) s n))
  have hF (n) := family_good T hf s n
  have hG (n) := family_good T (f:=T.proj ∘ f) (fun p => (hf p).proj T) s n
  have he (n : ℕ) :
      l1 μ (T.proj (family T s f n) - family T s (T.proj ∘ f) n) =
      mean μ (w n * family T s f n) - mean μ (w n * family T s (T.proj ∘ f) n) := by
    change l1 μ (d n) = _
    rw [← sign_mean,show signWeight (d n) = w n from rfl,
      mul_comm (w n) (family T s f n),mean_proj T (hF n) (hw n).good (hw n).1,
      mul_comm (T.proj _) (w n)]
    unfold d
    rw [mul_sub,mean_sub ((hw n).good.mul ((hF n).proj T))
      ((hw n).good.mul (hG n))]
  simp_rw [he,av_sub]
  exact weighted_pet T s f hT hs hf hw

end Progressions.PSZ.Mix.Rel
