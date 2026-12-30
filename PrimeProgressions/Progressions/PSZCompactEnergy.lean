import Progressions.PSZMixSquare
import Progressions.PSZCompactFactor

/-!
# A uniform finite cover for a family of integral operators

All that matters about a kernel here is the bound on its rows in the
fibre Hilbert space. Subtracting a rank-one term either reduces the
integrated energy by a fixed amount or all the outputs have small L¹
norm. Quantizing each of the finitely many scalar coefficients then gives
a finite cover independent of the particular fibre and the Hilbert space.
-/

noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Classical
namespace Progressions.PSZ.Relative
universe u
variable {X I : Type*} [MeasurableSpace X] {C d : ℝ}

private lemma colour_unit {η : ℝ} (hη : 0 < η) :
    ∃ (K : ℕ) (χ : ℝ → Fin K), ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → χ a = χ b →
      |a-b| ≤ η := by
  obtain ⟨t,_,ht,h⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).finite_cover_balls (half_pos hη)
  have he (a : ℝ) (ha : |a| ≤ 1) : ∃ k : ↥t, dist a k.val < η/2 := by
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (h (abs_le.mp ha))
    obtain ⟨hz',hz''⟩ := Set.mem_iUnion.mp hz
    exact ⟨⟨z,hz'⟩,Metric.mem_ball.mp hz''⟩
  choose f hf using he
  let := ht.fintype
  let e := Fintype.equivFin ↥t
  refine ⟨Fintype.card ↥t,fun a => if h : |a| ≤ 1 then e (f a h)
    else e (f 0 (by norm_num)),fun a b ha hb h₁ => ?_⟩
  simp only [dif_pos ha,dif_pos hb] at h₁
  have hx := hf a ha
  rw [e.injective h₁] at hx
  rw [← Real.dist_eq]
  exact (dist_triangle_right a b (f b hb).val).trans (by simpa using add_le_add hx.le (hf b hb).le)

private lemma int_sq {σ : Measure X} [IsProbabilityMeasure σ]
    {f : X → ℝ} (hf : Integrable f σ) (hb : ∀ x, |f x| ≤ C) :
    Integrable (fun x => f x ^ 2) σ := by
  simp_rw [pow_two]
  exact hf.bdd_mul hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)

private lemma int_sq_gt {σ : Measure X} [IsProbabilityMeasure σ]
    {f : X → ℝ} (hf : Integrable f σ) (hb : ∀ x, |f x| ≤ C)
    (hd : 0 < d) (h : d < ∫ x, |f x| ∂σ) :
    d^2 < ∫ x, f x ^ 2 ∂σ := by
  have hle : (∫ x, 2*d*|f x| ∂σ) ≤ ∫ x, f x ^ 2 + d ^ 2 ∂σ := by
    refine integral_mono (hf.abs.const_mul _) ((int_sq hf hb).add (integrable_const _))
      (fun x => ?_)
    change 2*d*|f x| ≤ f x ^ 2 + d ^ 2
    nlinarith [sq_nonneg (|f x| - d),sq_abs (f x)]
  rw [integral_const_mul,integral_add (int_sq hf hb) (integrable_const _),
    integral_const,probReal_univ,one_smul] at hle
  nlinarith

private lemma residual_energy {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : H} (hu : ‖u‖ ≤ 1) (v : H) :
    ‖v - ⟪u,v⟫ • u‖^2 ≤ ‖v‖^2 - ⟪u,v⟫^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm u v,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg u) hu (n:=2))
    (sq_nonneg ⟪u,v⟫)]

private lemma lifted_bound {a b c p q η : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hc : |c| ≤ C) (hp : |p-q| ≤ η/(2*C)) :
    |a-b| ≤ |(a-c*p) - (b-c*q)| + η/2 := by
  calc
    |a-b| = |(a-c*p) - (b-c*q) + c*(p-q)| := by ring_nf
    _ ≤ _ := by
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul]
      exact (mul_le_mul hc hp (abs_nonneg _) hC.le).trans
        (by field_simp; exact le_rfl)


private lemma cover_energy (hC : 0 < C) (hd : 0 < d) (n : ℕ) :
    ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ (σ : Measure X) [IsProbabilityMeasure σ]
      (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (u : I → H) (v : X → H) (E : X → ℝ),
      (∀ i, ‖u i‖ ≤ 1) → (∀ x, ‖v x‖ ≤ C) →
      (∀ i, Integrable (fun x => ⟪u i,v x⟫) σ) →
      Integrable E σ → (∀ x, ‖v x‖^2 ≤ E x) → (∫ x, E x ∂σ) < n*d^2 →
        ∃ χ : I → Fin K, ∀ i j, χ i = χ j →
          (∫ x, |⟪u i,v x⟫ - ⟪u j,v x⟫| ∂σ) ≤ 2*d + η := by
  induction n with
  | zero =>
    intro η hη
    refine ⟨1,fun σ _ H _ _ u v E _ _ _ _ hE hlt => ?_⟩
    rw [Nat.cast_zero,zero_mul] at hlt
    exact (hlt.not_ge (integral_nonneg (fun x => (sq_nonneg _).trans (hE x)))).elim
  | succ n ih =>
    intro η hη
    obtain ⟨K,hK⟩ := ih _ (half_pos hη)
    obtain ⟨N,χ,hχ⟩ := colour_unit (by positivity : 0 < η / (2*C))
    let code := Fintype.equivFin (Fin K × Fin N)
    refine ⟨Fintype.card (Fin K × Fin N) + 1,?_⟩
    intro σ hσ H hH hH' u v E hu hv hint hE he hlt
    by_cases low : ∀ i, (∫ x, |⟪u i,v x⟫| ∂σ) ≤ d
    · refine ⟨fun _ => 0,fun i j _ => ?_⟩
      refine (integral_mono ((hint i).sub (hint j)).abs ((hint i).abs.add (hint j).abs)
        (fun x => abs_sub _ _)).trans ?_
      simp only [Pi.add_apply]
      rw [integral_add (hint i).abs (hint j).abs]
      linarith [low i,low j]
    push Not at low
    obtain ⟨k,hk⟩ := low
    let c x := ⟪u k,v x⟫
    have hc (x : X) : |c x| ≤ C :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul (hu k) (hv x) (norm_nonneg _) zero_le_one).trans (one_mul C).le)
    let w x := v x - c x • u k
    have hw x : ‖w x‖^2 ≤ ‖v x‖^2 - c x^2 := residual_energy (hu k) _
    have hw' x : ‖w x‖ ≤ C :=
      (le_of_sq_le_sq (by nlinarith [hw x,sq_nonneg (c x)]) (norm_nonneg (v x))).trans (hv x)
    have eq i x : ⟪u i,w x⟫ = ⟪u i,v x⟫ - c x * ⟪u i,u k⟫ := by
      rw [show w x = _ from rfl,inner_sub_right,real_inner_smul_right]
    have hi i : Integrable (fun x => ⟪u i,w x⟫) σ := by
      simp_rw [eq]
      exact (hint i).sub ((hint k).mul_const _)
    have hs := int_sq (hint k) hc
    have hlt' : (∫ x, E x - c x^2 ∂σ) < n*d^2 := by
      rw [integral_sub hE hs]
      rw [Nat.cast_succ] at hlt
      linarith [int_sq_gt (hint k) hc hd hk]
    obtain ⟨φ,hφ⟩ := hK σ H u w (fun x => E x - c x ^ 2) hu hw' hi
      (hE.sub hs) (fun x => (hw x).trans (sub_le_sub_right (he x) _)) hlt'
    refine ⟨fun i => (code (φ i,χ ⟪u i,u k⟫)).succ,fun i j hij => ?_⟩
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (code.injective (Fin.succ_injective _ hij))
    have hone (i : I) : |⟪u i,u k⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans
      (mul_le_one₀ (hu i) (norm_nonneg _) (hu k))
    have hp := hχ _ _ (hone i) (hone j) h₂
    have hdiff := ((hi i).sub (hi j)).abs
    have hbound := integral_mono ((hint i).sub (hint j)).abs
      (hdiff.add (integrable_const (η/2))) (fun x => by
        change |⟪u i,v x⟫ - ⟪u j,v x⟫| ≤ |⟪u i,w x⟫ - ⟪u j,w x⟫| + η/2
        rw [eq,eq]
        exact lifted_bound hC hη (hc x) hp)
    simp only [Pi.add_apply] at hbound
    rw [integral_add hdiff (integrable_const _),integral_const,probReal_univ,one_smul] at hbound
    refine hbound.trans ?_
    exact (add_le_add_left (hφ i j h₁) _).trans (by linarith)


/-- A single finite number of colours works in every Hilbert space,
for every probability law on X and every choice of bounded rows. -/
theorem hilbert_cover (hC : 0 < C) (hd : 0 < d) :
    ∃ K : ℕ, ∀ (σ : Measure X) [IsProbabilityMeasure σ]
      (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (u : I → H) (v : X → H),
      (∀ i, ‖u i‖ ≤ C) → (∀ x, ‖v x‖ ≤ C) →
      (∀ i, Integrable (fun x => ⟪u i,v x⟫) σ) →
        ∃ χ : I → Fin K, ∀ i j, χ i = χ j →
          (∫ x, |⟪u i,v x⟫ - ⟪u j,v x⟫| ∂σ) ≤ d := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((C*C)^2 / (d/4)^2)
  obtain ⟨K,hK⟩ := cover_energy.{u} (X:=X) (I:=I) (mul_pos hC hC)
    (show 0 < d/4 by positivity) n _ (half_pos hd)
  refine ⟨K,?_⟩
  intro σ hσ H hH hH' u v hu hv hi
  let a i := C⁻¹ • u i
  let b x := C • v x
  have ha i : ‖a i‖ ≤ 1 := by
    simp only [a,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hC)]
    exact (inv_mul_le_iff₀ hC).mpr (by simpa using hu i)
  have hb x : ‖b x‖ ≤ C*C := by
    simp only [b,norm_smul,Real.norm_eq_abs,abs_of_pos hC]
    exact mul_le_mul_of_nonneg_left (hv x) hC.le
  have he i x : ⟪a i,b x⟫ = ⟪u i,v x⟫ := by
    simp [a,b,real_inner_smul_left,real_inner_smul_right,hC.ne']
  obtain ⟨χ,hχ⟩ := hK σ H a b (fun _ => (C*C)^2) ha hb (by simp_rw [he]; exact hi)
    (integrable_const _) (fun x => pow_le_pow_left₀ (norm_nonneg _) (hb x) _)
    (by rw [integral_const,probReal_univ,one_smul]; exact (div_lt_iff₀ (by positivity)).mp hn)
  simp_rw [he,show 2 * (d/4) + d/2 = d by ring] at hχ
  exact ⟨χ,hχ⟩

end Progressions.PSZ.Relative

