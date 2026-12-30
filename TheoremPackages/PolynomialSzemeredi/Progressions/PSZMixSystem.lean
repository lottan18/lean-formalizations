import Progressions.PSZLimit
import Progressions.PSZMix
import Progressions.PSZMixRank
import Mathlib.MeasureTheory.Function.L2Space

open Filter Finset Polynomial MeasureTheory
open scoped Topology RealInnerProductSpace Classical
noncomputable section
namespace Progressions.PSZ.Mix
variable {R : Type} [CommRing R]
/-! Weak mixing on the symbolic system of the correspondence principle.
Only continuous real observables are needed: in particular the indicator of the
cylinder at the origin is continuous. -/

abbrev Obs (R : Type) := C(R → Bool, ℝ)
abbrev State (R : Type) := ProbabilityMeasure (R → Bool)


def act (r : R) : Obs R →+* Obs R where
  toFun f := f.comp ⟨translate r,translate_cont r⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem act_apply (r : R) (f : Obs R) (x) : act r f x = f (translate r x) := rfl

@[simp] theorem act_zero (f : Obs R) : act 0 f = f := by
  ext x
  have e : translate 0 x = x := funext fun r => by simp [translate]
  rw [act_apply,e]

theorem act_act (r s : R) (f : Obs R) : act r (act s f) = act (r+s) f := by
  ext x
  have e : translate s (translate r x) = translate (r+s) x := by
    ext t; simp only [translate,add_assoc,add_comm s r]
  simp only [act_apply,e]

theorem act_norm (r : R) (f : Obs R) : ‖act r f‖ ≤ ‖f‖ := by
  apply ((act r f).norm_le (norm_nonneg _)).mpr
  exact fun x => f.norm_coe_le_norm _

def mean (μ : State R) (f : Obs R) := ∫ x, f x ∂(μ : Measure (R → Bool))

variable [Countable R]

omit [CommRing R] in
theorem obs_integrable (μ : State R) (f : Obs R) :
    Integrable f (μ : Measure (R → Bool)) := by
  exact (ContinuousMap.memLp (p:=1) (μ : Measure (R → Bool)) ℝ f).integrable le_rfl

theorem mean_act {μ : State R} (hμ : Invariant μ) (r : R) (f : Obs R) :
    mean μ (act r f) = mean μ f := by
  have h := integral_map (μ:=(μ : Measure (R → Bool))) (hμ r).measurable.aemeasurable f.continuous.aestronglyMeasurable
  rw [(hμ r).map_eq] at h
  exact h.symm

omit [CommRing R] in
theorem mean_sub (μ : State R) (f g : Obs R) : mean μ (f-g) = mean μ f - mean μ g := by
  exact integral_sub (obs_integrable μ f) (obs_integrable μ g)

omit [CommRing R] [Countable R] in
theorem mean_bound (μ : State R) (f : Obs R) : |mean μ f| ≤ ‖f‖ := by
  simpa [mean] using (norm_integral_le_of_norm_le_const (μ:=(μ : Measure (R → Bool)))
    (f:=f) (Eventually.of_forall f.norm_coe_le_norm))

omit [CommRing R] [Countable R] in
theorem mean_const (μ : State R) (r : ℝ) : mean μ (ContinuousMap.const _ r) = r := by
  simp [mean]

def hilb (μ : State R) (f : Obs R) := ContinuousMap.toLp 2 (μ : Measure (R → Bool)) ℝ f

omit [CommRing R] in
theorem hilb_pair (μ : State R) (f g : Obs R) : ⟪hilb μ f,hilb μ g⟫ = mean μ (g*f) := by
  simp [hilb,MeasureTheory.ContinuousMap.inner_toLp,mean]

omit [CommRing R] in
theorem hilb_bound (μ : State R) (f : Obs R) : ‖hilb μ f‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,hilb_pair,pow_two]
  exact (le_abs_self _).trans ((mean_bound _ _).trans (norm_mul_le _ _))

/-- Absolute Cesàro mixing for a single centered observable along every
nonzero direction of the lattice. -/
def WeakMix (μ : State R) : Prop :=
  ∀ r : R, r ≠ 0 → ∀ f : Obs R, mean μ f = 0 →
    Tendsto (fun N => av N (fun n => |mean μ (f * act (n • r) f)|)) atTop (𝓝 0)

def family (s : Finset R[X]) (f : R[X] → Obs R) (n : ℕ) : Obs R :=
  ∏ p ∈ s, act (p.eval (n:R)) (f p)

omit [Countable R] in
theorem family_bound (s : Finset R[X]) (f : R[X] → Obs R) (n : ℕ) :
    ‖family s f n‖ ≤ ∏ p ∈ s, ‖f p‖ := by
  exact (Finset.norm_prod_le _ _).trans (prod_le_prod (fun _ _ => norm_nonneg _)
    (fun p _ => act_norm _ _))

def Averages (μ : State R) (s : Finset R[X]) : Prop :=
  ∀ (f : R[X] → Obs R) (g : Obs R),
    Tendsto (fun N => av N (fun n => mean μ (g * family s f n))) atTop
      (𝓝 (mean μ g * ∏ p ∈ s, mean μ (f p)))

def Centered (μ : State R) (s : Finset R[X]) : Prop :=
  ∀ (f : R[X] → Obs R) (p : R[X]), p ∈ s → mean μ (f p) = 0 →
    Tendsto (fun N => av N (fun n => hilb μ (family s f n))) atTop (𝓝 0)

theorem centered_pair {μ : State R} {s : Finset R[X]} (hc : Centered μ s)
    (f : R[X] → Obs R) (p : R[X]) (hp : p ∈ s) (hz : mean μ (f p) = 0) (g : Obs R) :
    Tendsto (fun N => av N (fun n => mean μ (g * family s f n))) atTop (𝓝 0) := by
  have he := (hc f p hp hz).inner (𝕜:=ℝ) (tendsto_const_nhds (x:=hilb μ g))
  simp only [inner_zero_left,av_inner,hilb_pair] at he
  exact he


omit [Countable R] in
private theorem update_sub (s : Finset R[X]) (f : R[X] → Obs R)
    (p : R[X]) (hp : p ∈ s) (A : Obs R) (n : ℕ) :
    family s (Function.update f p (f p - A)) n =
      family s f n - family s (Function.update f p A) n := by
  have he (H : Obs R) : family s (Function.update f p H) n =
      act (p.eval (n:R)) H * ∏ q ∈ s.erase p, act (q.eval (n:R)) (f q) := by
    unfold family
    rw [← mul_prod_erase _ _ hp,Function.update_self]
    congr 1
    exact prod_congr rfl (fun q hq => by rw [Function.update_of_ne (mem_erase.mp hq).1])
  rw [he,he,map_sub,sub_mul,family,← mul_prod_erase _ _ hp]

/-- Center one observable at a time, keeping the index set unchanged. -/
theorem averages_of_centered {μ : State R} {s : Finset R[X]} (hc : Centered μ s) :
    Averages μ s := by
  intro f g
  suffices ∀ t : Finset R[X], t ⊆ s → ∀ F : R[X] → Obs R,
      (∀ p ∈ s, p ∉ t → F p = ContinuousMap.const _ (mean μ (f p))) →
      (∀ p ∈ t, F p = f p) →
      Tendsto (fun N => av N (fun n => mean μ (g * family s F n))) atTop
        (𝓝 (mean μ g * ∏ p ∈ s, mean μ (f p))) by
    exact this s (Subset.refl _) f (fun _ hp hn => (hn hp).elim) (fun _ _ => rfl)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ F he _
    have eq (n : ℕ) : mean μ (g * family s F n) = mean μ g * ∏ p ∈ s, mean μ (f p) := by
      rw [mean,mean,← integral_mul_const]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      rw [ContinuousMap.mul_apply,family,ContinuousMap.prod_apply]
      congr 1
      apply prod_congr rfl
      intro p hp
      rw [he p hp (notMem_empty p)]
      rfl
    simp_rw [eq]
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun N hN =>
      (av_const hN _).symm)
  | @insert p t hp ih =>
    intro ht F he hf
    obtain ⟨hps,hts⟩ := insert_subset_iff.mp ht
    let A : Obs R := ContinuousMap.const _ (mean μ (f p))
    have hi := ih hts (Function.update F p A) (by
      intro q hq hn
      by_cases e : q = p
      · subst q; rw [Function.update_self]
      · rw [Function.update_of_ne e,he q hq (by simp [e,hn])])
      (fun q hq => by
        rw [Function.update_of_ne (show q ≠ p by rintro rfl; exact hp hq),hf q (mem_insert_of_mem hq)])
    have hz : mean μ (Function.update F p (F p - A) p) = 0 := by
      rw [Function.update_self,mean_sub,hf p (mem_insert_self _ _),mean_const,sub_self]
    have h := (centered_pair hc (Function.update F p (F p-A)) p hps hz g).add hi
    simp only [update_sub s F p hps A,mul_sub,mean_sub,av_sub,sub_add_cancel,zero_add] at h
    exact h

end Progressions.PSZ.Mix

