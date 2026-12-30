import Progressions.PSZMixProjection

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace Classical ENNReal
noncomputable section
namespace Progressions.PSZ.Mix.Rel

variable {Ω : Type*} {u : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {R : Type} [CommRing R] (T : System R μ) {F G : Ω × Ω → ℝ} {r : R} {C : ℝ}

lemma prod_le (hu : u ≤ m) : u.prod u ≤ m.prod m :=
  sup_le_sup (MeasurableSpace.comap_mono hu) (MeasurableSpace.comap_mono hu)

@[simp] lemma diag_zero (x : Ω × Ω) : T.diag 0 x = x := by
  simp [System.diag,Prod.map,T.zero]

lemma diag_add (g h : R) (x : Ω × Ω) : T.diag (g+h) x = T.diag g (T.diag h x) := by
  simp [System.diag,Prod.map,T.add]

lemma diag_iterate (r : R) (n : ℕ) : (T.diag r)^[n] = T.diag (n • r) := by
  induction n with
  | zero => ext x <;> simp
  | succ n ih =>
    ext x <;> rw [Function.iterate_succ_apply,ih,add_smul,one_smul,diag_add]

/-- Translation symmetries hold everywhere for the chosen kernel. -/
def fixed (F : Ω × Ω → ℝ) : AddSubgroup R where
  carrier := {g | ∀ x, F (T.diag g x) = F x}
  zero_mem' := fun x => by rw [diag_zero]
  add_mem' := by
    intro a b ha hb x
    rw [diag_add,ha,hb]
  neg_mem' := by
    intro a ha x
    have h := ha (T.diag (-a) x)
    rw [← diag_add,add_neg_cancel,diag_zero] at h
    exact h.symm

lemma fixed_apply {g : R} (h : g ∈ fixed T F) (x : Ω × Ω) : F (T.diag g x) = F x := h x

def projected (r : R) (F : Ω × Ω → ℝ) (σ : ℕ → ℕ) (x : Ω × Ω) :=
  seqLimit (fun i => av (σ i) fun n => F (T.diag (n • r) x))

private lemma projected_meas_aux {X : Type*} [MeasurableSpace X]
    {g : X → X} {p : X → ℝ} (hg : Measurable g) (hp : Measurable p)
    (σ : ℕ → ℕ) :
    Measurable fun x => seqLimit fun i => av (σ i) fun n => p (g^[n] x) := by
  apply measurable_seqLimit
  intro i
  simp_rw [av_real]
  exact ((range (σ i)).measurable_sum fun n _ => hp.comp (hg.iterate n)).div_const _

lemma projected_meas (hm : Measurable[u,u] (T.move r)) (hF : Measurable[u.prod u] F)
    (σ : ℕ → ℕ) : Measurable[u.prod u] (projected T r F σ) := by
  have hd : Measurable[u.prod u,u.prod u] (T.diag r) :=
    @Measurable.prodMap Ω Ω Ω Ω u u u u _ _ hm hm
  have h := @projected_meas_aux (Ω × Ω) (u.prod u) _ _ hd hF σ
  simp only [diag_iterate] at h
  exact h

lemma projected_bound (hF : ∀ z, |F z| ≤ C) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (r : R) (z : Ω × Ω) : |projected T r F σ z| ≤ C := by
  apply seqLimit_bound
  filter_upwards [hσ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with i hi
  rw [← Real.norm_eq_abs]
  exact av_norm_le hi (fun n => by rw [Real.norm_eq_abs]; exact hF _)

lemma projected_fixed (hF : ∀ z, |F z| ≤ C) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (r : R) : r ∈ fixed T (projected T r F σ) := by
  intro x
  apply seqLimit_congr
  have h := (tendsto_const_div_atTop_nhds_zero_nat (2*C*(↑(1:ℕ):ℝ))).comp hσ.tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun i => dist_nonneg) ?_
  intro i
  let v := fun n : ℕ => F (T.diag (n • r) x)
  have hv (n) : ‖v n‖ ≤ C := by rw [Real.norm_eq_abs]; exact hF _
  have he (n : ℕ) : v (1+n) = F (T.diag (n • r) (T.diag r x)) := by
    unfold v
    rw [add_comm,add_smul,one_smul,diag_add]
  have hb := av_shift_norm hv (σ i) 1
  simp only [he] at hb
  dsimp only
  rw [dist_eq_norm]
  exact hb

lemma projected_preserves (σ : ℕ → ℕ) (r : R) :
    fixed T F ≤ fixed T (projected T r F σ) := by
  intro g hg x
  have he (n : ℕ) : F (T.diag (n • r) (T.diag g x)) = F (T.diag (n • r) x) := by
    rw [← diag_add,add_comm,diag_add,fixed_apply T hg]
  simp only [projected,he]

variable [IsProbabilityMeasure μ] [StandardBorelSpace Ω]

def Projects (r : R) (F G : Ω × Ω → ℝ) : Prop :=
  Tendsto (fun N => av N (fun n => hilb T.square (F ∘ T.diag (n • r)))) atTop
    (𝓝 (hilb T.square G))

/-- Project a bounded kernel onto the functions invariant under the
diagonal action of r, retaining every earlier symmetry. -/
theorem projection_exists (hu : u ≤ m) (hm : Measurable[u,u] (T.move r))
    (hF : Measurable[u.prod u] F) (hb : ∀ z, |F z| ≤ C) :
    ∃ G : Ω × Ω → ℝ, Measurable[u.prod u] G ∧ (∀ z, |G z| ≤ C) ∧
      r ∈ fixed T G ∧ fixed T F ≤ fixed T G ∧ Projects T r F G := by
  have hf : Good T.square F := good_bounded (hF.mono (prod_le hu) le_rfl) hb
  obtain ⟨L,hL⟩ := hilb_ergodic (square_inv T r) hf
  simp only [diag_iterate] at hL
  obtain ⟨σ,hσ,he⟩ := hilb_limit
    (v:=fun n : ℕ => F ∘ T.diag (n • r)) (fun n => hf.comp (square_inv T _)) hL
  have hm' := projected_meas T hm hF σ
  have hb' := projected_bound T hb hσ r
  refine ⟨_,hm',hb',projected_fixed T hb hσ r,projected_preserves T σ r,?_⟩
  have hg : Good T.square (projected T r F σ) :=
    good_bounded (hm'.mono (prod_le hu) le_rfl) hb'
  have hG : hilb T.square (projected T r F σ) = L := Lp.ext ((hilb_coe hg).trans he)
  unfold Projects
  rw [hG]
  exact hL

end Progressions.PSZ.Mix.Rel
