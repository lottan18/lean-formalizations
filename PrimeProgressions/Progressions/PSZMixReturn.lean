import Progressions.PSZMixPairs
import Progressions.PSZCorrespondence

open Filter Finset Polynomial MeasureTheory
open scoped Topology RealInnerProductSpace Classical NNReal
noncomputable section
namespace Progressions.PSZ.Mix
variable {R : Type} [CommRing R] [Countable R] {d D k : ℕ}

/-! Weak mixing implies polynomial recurrence for the stationary binary
process, including repeated shifts and a polynomial identically zero. -/

def obsZero (R : Type) [CommRing R] : Obs R :=
  ⟨(atZero R).indicator 1,clopen_atZero.continuous_indicator continuous_const⟩

theorem mean_obsZero (μ : State R) :
    mean μ (obsZero R) = (μ (atZero R) : ℝ) :=
  integral_indicator_one clopen_atZero.isOpen.measurableSet

def indices (P : Fin k → R[X]) := (univ.image P).erase 0

omit [Countable R] in
theorem indices_proper {P : Fin k → R[X]} (hp : ∀ j, (P j).coeff 0 = 0) :
    proper (indices P) ((indices P).sup natDegree) := by
  intro q hq
  refine ⟨?_,?_,le_sup (f:=natDegree) hq⟩
  · obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_erase.mp hq).2
    exact hp j
  · obtain ⟨hn,hm⟩ := mem_erase.mp hq
    obtain ⟨j,_,rfl⟩ := mem_image.mp hm
    by_contra! h
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    rw [hp j,map_zero] at he
    exact hn he

omit [Countable R] in
theorem act_obsZero (r : R) (x : R → Bool) :
    (act r (obsZero R)) x = if x r = true then 1 else 0 := by
  simp [obsZero,Set.indicator_apply,atZero,translate]

def corrEvent (P : Fin k → R[X]) (n : ℕ) : Set (R → Bool) :=
  atZero R ∩ cylinder (fun j => (P j).eval (n:R))

omit [Countable R] in
theorem corr_eq (P : Fin k → R[X]) (n : ℕ) (x : R → Bool) :
    (obsZero R * family (indices P) (fun _ => obsZero R) n) x =
    (corrEvent P n).indicator 1 x := by
  rw [Set.indicator_apply,Pi.one_apply,ContinuousMap.mul_apply,family,ContinuousMap.prod_apply]
  simp only [act_obsZero]
  by_cases h : x 0 = true
  · have hv : obsZero R x = 1 := Set.indicator_of_mem (s:=atZero R) h _
    rw [hv,one_mul]
    split
    · rename_i hx
      apply prod_eq_one
      intro p hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_erase.mp hp).2
      exact if_pos (cylinder_iff.mp hx.2 j)
    · rename_i hx
      obtain ⟨j,hj⟩ := not_forall.mp (mt cylinder_iff.mpr
        (show x ∉ cylinder (fun j => (P j).eval (n:R)) from fun hm => hx ⟨h,hm⟩))
      have hn : P j ≠ 0 := by
        intro hz
        exact hj (by simpa [hz] using h)
      exact prod_eq_zero (mem_erase.mpr ⟨hn,mem_image_of_mem P (mem_univ j)⟩) (if_neg hj)
  · have hv : obsZero R x = 0 := Set.indicator_of_notMem (s:=atZero R) h _
    rw [hv,zero_mul,if_neg (fun hx => h hx.1)]

theorem corr_mean (μ : State R) (P : Fin k → R[X]) (n : ℕ) :
    mean μ (obsZero R * family (indices P) (fun _ => obsZero R) n) =
      (μ (corrEvent P n) : ℝ) := by
  rw [mean]
  simp_rw [corr_eq]
  exact integral_indicator_one
    (clopen_atZero.isOpen.measurableSet.inter (clopen_cylinder _).isOpen.measurableSet)

theorem cylinder_mean [IsAddTorsionFree R] {μ : State R} (hμ : Invariant μ)
    (hd : 0 < μ (atZero R)) (hw : WeakMix μ)
    (P : Fin k → R[X]) (hp : ∀ j, (P j).coeff 0 = 0) :
    ∃ b : ℝ, 0 < b ∧ ∃ K : ℕ, ∀ M, K ≤ M →
      b ≤ (∑ n ∈ Icc 1 M, (μ (cylinder (fun j => (P j).eval (n:R))) : ℝ)) / M := by
  let m := (μ (atZero R) : ℝ)
  let c := m * ∏ _p ∈ indices P, m
  let a := fun n => (μ (corrEvent P n) : ℝ)
  have hm : 0 < m := NNReal.coe_pos.mpr hd
  have hc : 0 < c := mul_pos hm (prod_pos (fun _ _ => hm))
  have ht : Tendsto (fun N => av N a) atTop (𝓝 c) := by
    have hv := weak_mixing_pet _ μ hμ hw (indices_proper hp) (fun _ => obsZero R) (obsZero R)
    simp only [corr_mean,mean_obsZero] at hv
    exact hv
  have hb (n : ℕ) : ‖a n‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold a; positivity)]
    exact measureReal_le_one (μ:=(μ : Measure (R → Bool))) (s:=corrEvent P n)
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((ht.eventually_const_lt (show 3*c/4 < c by linarith)).and
    ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).eventually_lt_const (show 0 < c/4 by positivity)))
  refine ⟨c/2,by positivity,K,?_⟩
  intro M hM
  obtain ⟨h1,h2⟩ := hK M hM
  have he := av_shift_norm hb M 1
  rw [Real.norm_eq_abs] at he
  norm_num at he
  have he' : c/2 ≤ av M (fun n => a (1+n)) := by linarith [(abs_le.mp he).1]
  have hr : Icc 1 M = Ico 1 (M+1) := by ext; simp
  rw [hr,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  rw [av_real] at he'
  refine he'.trans (div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity))
  intro n _
  exact measureReal_mono (μ:=(μ : Measure (R → Bool))) (Set.inter_subset_right)

def asPoly (v : Lattice d D) : (Lattice d D)[X] :=
  ∑ l : Fin D, monomial (l.val+1) (fun (i : Fin d) (u : Fin D) => if l = u then v i l else 0)

theorem asPoly_eval (v : Lattice d D) (n : ℕ) :
    (asPoly v).eval (n:Lattice d D) = (fun i l => v i l * (n:ℤ)^(l.val+1)) := by
  rw [asPoly,eval_finsetSum]
  ext i l
  simp [Finset.sum_apply,eval_monomial,Pi.mul_apply,Pi.pow_apply,Pi.natCast_apply,ite_mul]

theorem asPoly_zero (v : Lattice d D) : (asPoly v).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero,← Nat.cast_zero (R:=Lattice d D),asPoly_eval]
  ext; simp

theorem weak_cylinder_mean {μ : Process d D} (hμ : Invariant μ)
    (hd : 0 < μ (atZero (Lattice d D))) (hw : WeakMix μ)
    (c : Fin k → Lattice d D) :
    ∃ b : ℝ, 0 < b ∧ ∃ K : ℕ, ∀ M, K ≤ M →
      b ≤ (∑ n ∈ Icc 1 M, (μ (cylinder (lift c n)) : ℝ)) / M := by
  have h := cylinder_mean hμ hd hw (fun j => asPoly (c j)) (fun j => asPoly_zero _)
  simp only [asPoly_eval] at h
  exact h

theorem weak_returns {μ : Process d D} (hμ : Invariant μ)
    (hd : 0 < μ (atZero (Lattice d D))) (hw : WeakMix μ)
    (c : Fin k → Lattice d D) : Returns μ c := by
  obtain ⟨b,hb,K,hK⟩ := weak_cylinder_mean hμ hd hw c
  by_contra hno
  have hz (n : ℕ) (hn : n ∈ Icc 1 K) : (μ (cylinder (lift c n)) : ℝ) = 0 :=
    by simp [nonpos_iff_eq_zero.mp (not_lt.mp (fun ht => hno ⟨n,(mem_Icc.mp hn).1,ht⟩))]
  have hs := hK K le_rfl
  rw [sum_eq_zero hz,zero_div] at hs
  exact hb.not_ge hs

end Progressions.PSZ.Mix

