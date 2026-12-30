import GroupIntersective.Cutoff

/-! Section 8. The terminal interval integral in the variable y = u / f'(Y),
the inverse function, and the passage to a Weyl sum with a shorter endpoint. -/
noncomputable section
open Real Polynomial Finset MeasureTheory GroupIntersective.Sieve
open scoped Classical
namespace GroupIntersective
variable {h : ℤ[X]} (hi : IsIntersective h) (hs : PositiveShape h) {ℓ : ℕ}
    (hℓ : 0 < ℓ) {Y : ℝ} (hY : 2 ≤ Y)

def terminalSum (f : ℤ[X]) (U Y β u : ℝ) : ℂ :=
  ∑ n ∈ siftedBox f U Y with u ≤ Dweight f n, e (β * (f.eval n:ℤ))

include hs hℓ hY in
theorem terminal_integral (U β : ℝ) :
    let f := auxiliary hi ℓ
    let D := evalR f.derivative Y
    phaseSum f U Y β (Dweight f) =
      (D:ℂ) * ∫ y in Set.Icc (0:ℝ) 1, terminalSum f U Y β (y*D) := by
  intro f D
  have hD : 0 < D := (equation_4_4 hi hs hℓ (t:=Y) (by linarith)).2.1
  let S := siftedBox f U Y
  let F := fun n : ℤ => e (β * (f.eval n:ℤ))
  let G := fun n : ℤ => (Set.Iic (Dweight f n / D)).indicator fun _ => F n
  have hiG : ∀ n ∈ S, IntegrableOn (G n) (Set.Icc (0:ℝ) 1) :=
    fun _ _ => continuous_const.integrableOn_Icc.indicator measurableSet_Iic
  have he (y : ℝ) : terminalSum f U Y β (y*D) = ∑ n ∈ S, G n y := by
    rw [terminalSum,sum_filter]
    simp [G,F,S,Set.indicator,le_div_iff₀ hD]
  simp_rw [he]
  rw [integral_finsetSum S hiG,mul_sum,phaseSum]
  apply sum_congr rfl
  intro n hn
  have ht := mem_siftedBox hn
  have hpos : 0 < Dweight f n := (equation_4_4 hi hs hℓ ht.1).2.1
  have hle : Dweight f n ≤ D := (equation_8_11 hi hs hℓ hY ht).1
  have hI : Set.Icc 0 1 ∩ Set.Iic (Dweight f n / D) = Set.Icc 0 (Dweight f n / D) := by
    ext x
    exact ⟨fun ⟨h1,h2⟩ => ⟨h1.1,h2⟩,fun ⟨h1,h2⟩ =>
      ⟨⟨h1,h2.trans ((div_le_one hD).mpr hle)⟩,h2⟩⟩
  unfold G F
  rw [setIntegral_indicator measurableSet_Iic,hI,setIntegral_const,Real.volume_real_Icc,sub_zero,
    max_eq_left (by positivity),Complex.real_smul,Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr hD.ne']

include hs hℓ hY in
theorem inverse_derivative {u : ℝ} (hu : u ≤ evalR (auxiliary hi ℓ).derivative Y) :
    let f := auxiliary hi ℓ
    ∃ t ∈ Set.Icc 1 Y, ∀ x ∈ Set.Icc 1 Y, u ≤ evalR f.derivative x ↔ t ≤ x := by
  intro f
  have hm : StrictMonoOn (evalR f.derivative) (Set.Icc 1 Y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (continuous_evalR _).continuousOn
    intro x hx
    unfold evalR
    rw [(f.derivative.hasDerivAt_aeval x).deriv]
    exact (equation_4_4 hi hs hℓ (interior_subset hx).1).2.2
  by_cases h1 : u ≤ evalR f.derivative 1
  · have h1Y : (1:ℝ) ∈ Set.Icc 1 Y := ⟨le_rfl,by linarith⟩
    exact ⟨1,h1Y,fun x hx => iff_of_true (h1.trans (hm.monotoneOn h1Y hx hx.1)) hx.1⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show 1 ≤ Y by linarith)
    (continuous_evalR f.derivative).continuousOn (show u ∈ Set.Icc _ _ from ⟨le_of_not_ge h1,hu⟩)
  exact ⟨t,ht,fun x hx => by rw [← he, hm.le_iff_le ht hx]⟩

include hs hℓ hY in
theorem equation_8_14 {R U β : ℝ} (hR : 0 < R)
    (hl : R * evalR (auxiliary hi ℓ) Y ≤
      ‖phaseSum (auxiliary hi ℓ) U Y β (Dweight (auxiliary hi ℓ))‖) :
    let f := auxiliary hi ℓ
    let D := evalR f.derivative Y
    ∃ y ∈ Set.Icc (0:ℝ) 1, R * Y / (8 * (h.natDegree:ℝ)^2) ≤ ‖terminalSum f U Y β (y*D)‖ := by
  intro f D
  let X := evalR f Y
  have hD : 0 < D := (equation_4_4 hi hs hℓ (t:=Y) (by linarith)).2.1
  have hx : 0 < X := (equation_4_4 hi hs hℓ (t:=Y) (by linarith)).1
  have hy : 0 < Y := by linarith
  have hle : D ≤ 4*(h.natDegree:ℝ)^2*(X/Y) :=
    (equation_8_11 hi hs hℓ hY (x:=Y) ⟨by linarith,le_rfl⟩).2
  have hk : 0 < (h.natDegree:ℝ)^2 := by
    by_contra! h0
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 4*(h.natDegree:ℝ)^2 ≤ 0 by linarith)
      (show 0 ≤ X/Y by positivity)]
  let A := R*Y/(8*(h.natDegree:ℝ)^2)
  by_contra! hn
  have hA : IntegrableOn (fun _ => A) (Set.Icc (0:ℝ) 1) := continuous_const.integrableOn_Icc
  have hb : ‖∫ y in Set.Icc (0:ℝ) 1, terminalSum f U Y β (y*D)‖ ≤ A := by
    refine (norm_integral_le_of_norm_le hA
      ((ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun y hy => (hn y hy).le))).trans_eq ?_
    rw [setIntegral_const,Real.volume_real_Icc]
    norm_num
  rw [terminal_integral hi hs hℓ hY,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD] at hl
  have hu : R * X ≤ 4*(h.natDegree:ℝ)^2*(X/Y) * A :=
    hl.trans (mul_le_mul hle hb (norm_nonneg _) (hD.le.trans hle))
  have he : 4*(h.natDegree:ℝ)^2*(X/Y) * A = R*X/2 := by
    unfold A
    have hp : (h.natDegree:ℝ) ≠ 0 := by intro hp; simp [hp] at hk
    field_simp
    norm_num
  linarith [mul_pos hR hx]

include hs hℓ hY in
theorem terminal_eq_difference {u : ℝ} (hu : u ≤ evalR (auxiliary hi ℓ).derivative Y) (U β : ℝ) :
    let f := auxiliary hi ℓ
    ∃ t ∈ Set.Icc 1 Y, terminalSum f U Y β u =
      weylSum f U Y β - weylSum f U ((⌈t⌉:ℝ)-1) β := by
  intro f
  obtain ⟨t,ht,hinv⟩ := inverse_derivative hi hs hℓ hY hu
  refine ⟨t,ht,?_⟩
  let S := siftedBox f U Y
  have he : S.filter (fun n => ¬u ≤ Dweight f n) = siftedBox f U ((⌈t⌉:ℝ)-1) := by
    ext n
    have hiff : n ≤ ⌊(⌈t⌉:ℝ)-1⌋ ↔ (n:ℝ) < t := by
      rw [Int.floor_sub_one,Int.floor_intCast,← Int.lt_ceil]
      omega
    constructor
    · intro hn
      obtain ⟨hn',hnot⟩ := mem_filter.mp hn
      have hh : (n:ℝ) < t := lt_of_not_ge (fun h => hnot ((hinv n (mem_siftedBox hn')).mpr h))
      obtain ⟨hn1,hn2⟩ := mem_filter.mp hn'
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hn1).1,hiff.mpr hh⟩,hn2⟩
    · intro hn
      obtain ⟨hn1,hn2⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn1
      have hh := hiff.mp hu
      have hx := hh.le.trans ht.2
      have hn' : n ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,Int.le_floor.mpr hx⟩,hn2⟩
      exact mem_filter.mpr ⟨hn',fun h => hh.not_ge ((hinv n (mem_siftedBox hn')).mp h)⟩
  rw [eq_sub_iff_add_eq]
  have hr := sum_filter_add_sum_filter_not S (fun n => u ≤ Dweight f n)
    (fun n => e (β * (f.eval n:ℤ)))
  rw [he] at hr
  exact hr

include hs hℓ hY in
theorem equation_8_15 {R U β : ℝ} (hR : 0 < R)
    (hl : R * evalR (auxiliary hi ℓ) Y ≤
      ‖phaseSum (auxiliary hi ℓ) U Y β (Dweight (auxiliary hi ℓ))‖) :
    let r := R / (16*(h.natDegree:ℝ)^2)
    ∃ N : ℝ, r*Y ≤ N ∧ N ≤ Y ∧ r*N ≤ ‖weylSum (auxiliary hi ℓ) U N β‖ := by
  intro r
  let f := auxiliary hi ℓ
  let D := evalR f.derivative Y
  have hD : 0 < D := (equation_4_4 hi hs hℓ (t:=Y) (by linarith)).2.1
  obtain ⟨y,hy,hbig⟩ := equation_8_14 hi hs hℓ hY hR hl
  obtain ⟨t,ht,hsub⟩ := terminal_eq_difference hi hs hℓ hY
    (show y*D ≤ D from mul_le_of_le_one_left hD.le hy.2) U β
  rw [hsub] at hbig
  let Z := (⌈t⌉:ℝ)-1
  have hz : 0 ≤ Z := sub_nonneg.mpr (ht.1.trans (Int.le_ceil t))
  have hz' : Z ≤ Y := by unfold Z; linarith [Int.ceil_lt_add_one t,ht.2]
  let S := fun N => ‖weylSum f U N β‖
  have h2 : 2*(r*Y) ≤ S Y + S Z := by
    apply le_trans _ (hbig.trans (norm_sub_le _ _))
    unfold r
    exact le_of_eq (by ring)
  obtain ⟨N,hN,hNY,hsum⟩ : ∃ N : ℝ, 0 ≤ N ∧ N ≤ Y ∧ r*Y ≤ S N := by
    by_cases h : r*Y ≤ S Y
    · exact ⟨Y,by linarith,le_rfl,h⟩
    exact ⟨Z,hz,hz',by linarith⟩
  exact ⟨N,hsum.trans (weylSum_le _ hN _ _),hNY,
    (mul_le_mul_of_nonneg_left hNY (by unfold r; positivity)).trans hsum⟩

end GroupIntersective
