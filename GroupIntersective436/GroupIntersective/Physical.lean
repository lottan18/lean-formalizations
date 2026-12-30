import GroupIntersective.MiddleSieve

/-! The positive contribution from y=x+f(n) and the restriction to the
middle interval in (10.6)–(10.8). -/
noncomputable section
open Real Polynomial Finset GroupIntersective.Sieve
open scoped Classical
namespace GroupIntersective

def physical (A : Finset ℤ) (X : ℝ) (g : ℤ → ℝ) :=
  ∑ x ∈ A, ∑ y ∈ box X, g (x-y)

def prefixCard (A : Finset ℤ) (X : ℝ) (f : ℤ[X]) (n : ℤ) :=
  ((A ∩ box (X - (f.eval n:ℤ))).card:ℝ)

variable {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree) (hs : PositiveShape h)
    {w : ℝ → ℝ} (hw : SmoothWeight w) {ℓ : ℕ} (hℓ : 0 < ℓ)

include hs hℓ in
theorem signed_terms {n : ℤ} {U Y : ℝ} (hn : n ∈ siftedBox (auxiliary hi ℓ) U Y) :
    0 < (auxiliary hi ℓ).eval n ∧ 0 < Dweight (auxiliary hi ℓ) n := by
  have hh := equation_4_4 hi hs hℓ (mem_siftedBox hn).1
  have hp : 0 < evalR (auxiliary hi ℓ) (n:ℝ) := hh.1
  rw [evalR_int] at hp
  exact ⟨by exact_mod_cast hp,hh.2.1⟩

include hk hs hw hℓ in
theorem equation_10_6 (U X Y : ℝ) (A : Finset ℤ) :
    let f := auxiliary hi ℓ
    J f U * (∑ x ∈ A, ∑ n ∈ siftedBox f U Y,
      if x + f.eval n ∈ box X then smoothD w f X n else 0) ≤
      physical A X (weight w f U X Y) := by
  intro f
  have hJ := J_pos (show 2 ≤ f.natDegree by unfold f; rwa [auxiliary_degree hi hℓ]) U
  unfold physical weight
  simp_rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hJ.le
  apply sum_le_sum
  intro x _
  rw [sum_comm]
  apply sum_le_sum
  intro n hn
  have hd : 0 ≤ smoothD w f X n :=
    mul_nonneg (signed_terms hi hs hℓ hn).2.le (hw.range _).1
  apply le_trans (b:=∑ y ∈ box X, if x+f.eval n = y then smoothD w f X n else 0)
  · rw [sum_ite_eq]
  · apply sum_le_sum
    intro y _
    simp only [show x-y = -f.eval n ↔ x+f.eval n = y by omega]
    exact le_add_of_nonneg_left (by split <;> first | assumption | exact le_rfl)

include hk hs hw hℓ in
theorem equation_10_7 (U X Y : ℝ) (A : Finset ℤ) (hA : A ⊆ box X) :
    let f := auxiliary hi ℓ
    J f U * (∑ n ∈ siftedBox f U Y, smoothD w f X n * prefixCard A X f n) ≤
      physical A X (weight w f U X Y) := by
  intro f
  apply le_trans _ (equation_10_6 hi hk hs hw hℓ U X Y A)
  rw [sum_comm (s:=A)]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro n hn
  have hp : 0 < f.eval n := (signed_terms hi hs hℓ hn).1
  have he : A.filter (fun x => x + f.eval n ∈ box X) = A ∩ box (X-(f.eval n:ℤ)) := by
    ext x
    simp only [mem_filter,mem_inter,box,mem_Icc,Int.le_floor,Int.cast_add,le_sub_iff_add_le]
    exact and_congr_right fun hx =>
      and_congr_left fun _ => by have := (mem_Icc.mp (hA hx)).1; omega
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,prefixCard,mul_comm]

include hs hℓ in
theorem middle_mem {u v Y X U : ℝ} (hu : 1 ≤ u) (hv : v ≤ Y)
    (hu' : evalR (auxiliary hi ℓ) u = X/4) (hv' : evalR (auxiliary hi ℓ) v = 3*X/4)
    {n : ℤ} (hn : n ∈ (spanI u v).filter (W (auxiliary hi ℓ) U)) :
    let f := auxiliary hi ℓ
    n ∈ siftedBox f U Y ∧ X/4 < (f.eval n:ℤ) ∧ ((f.eval n:ℤ):ℝ) ≤ 3*X/4 := by
  intro f
  obtain ⟨hn₁,hn₂⟩ := mem_filter.mp hn
  obtain ⟨ha,hb⟩ := mem_spanI.mp hn₁
  have h1 := hu.trans ha.le
  have hm := auxiliary_strict hi hs hℓ
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast h1,Int.le_floor.mpr (hb.trans hv)⟩,hn₂⟩,?_⟩
  rw [← evalR_int,← hu',← hv']
  exact ⟨hm hu h1 ha,hm.monotoneOn h1 (h1.trans hb) hb⟩

include hk hs hw hℓ in
theorem equation_10_8 {u v Y X U : ℝ} (hx : 0 < X) (hu : 1 ≤ u) (hv : v ≤ Y)
    (hu' : evalR (auxiliary hi ℓ) u = X/4) (hv' : evalR (auxiliary hi ℓ) v = 3*X/4)
    (A : Finset ℤ) (hA : A ⊆ box X)
    (hsmall : physical A X (weight w (auxiliary hi ℓ) U X Y) ≤ density A X*X^2/256) :
    let f := auxiliary hi ℓ
    J f U * (∑ n ∈ (spanI u v).filter (W f U), Dweight f n * prefixCard A X f n) ≤
      density A X*X^2/128 := by
  intro f
  have hJ := J_pos (show 2 ≤ f.natDegree by unfold f; rwa [auxiliary_degree hi hℓ]) U
  have hbound := (equation_10_7 hi hk hs hw hℓ U X Y A hA).trans hsmall
  have hsub : (spanI u v).filter (W f U) ⊆ siftedBox f U Y :=
    fun _ hn => (middle_mem hi hs hℓ hu hv hu' hv' hn).1
  have hle : (∑ n ∈ (spanI u v).filter (W f U), smoothD w f X n * prefixCard A X f n) ≤
      ∑ n ∈ siftedBox f U Y, smoothD w f X n * prefixCard A X f n := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro n hn _
    exact mul_nonneg (mul_nonneg (signed_terms hi hs hℓ hn).2.le (hw.range _).1)
      (by unfold prefixCard; positivity)
  apply le_trans (b:=2*(J f U*∑ n ∈ (spanI u v).filter (W f U), smoothD w f X n * prefixCard A X f n))
  · rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hJ.le
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    obtain ⟨hmem,h₁,h₂⟩ := middle_mem hi hs hℓ hu hv hu' hv' hn
    have hh : (1:ℝ)/2 ≤ w ((f.eval n:ℤ)/X) := hw.lower _
      ⟨(le_div_iff₀ hx).mpr (by unfold f; linarith),(div_le_iff₀ hx).mpr (by unfold f; linarith)⟩
    have hd : 0 < Dweight f n := (signed_terms hi hs hℓ hmem).2
    rw [smoothD,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by unfold prefixCard; positivity)
    nlinarith
  · linarith [((mul_le_mul_of_nonneg_left hle hJ.le).trans hbound)]

end GroupIntersective
