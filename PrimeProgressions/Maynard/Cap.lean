import Progressions.TwinRough
import Progressions.TwinCRT
import PrimeGapsTheory.ArithmeticFunction.LYTransform.Basic
import PrimeGapsTheory.Sieve.Transforms.YmAjNeRj.Harmonic

/-!
# A uniform bound for the Maynard weight on rough translates

For each d dividing one translate, the factor d/φ(d) is bounded by
two to the number of prime factors of that translate. After removing
d from a squarefree multiple, the remaining reciprocal totient sum
still has the coprimality restriction with W.
-/

open Finset Filter Real PrimeGaps PrimeGaps.MaynardOffDiagonal
open scoped Classical
noncomputable section
namespace Progressions.Twins

variable {H : Finset ℕ} {ε B A : ℝ} {k W R N n t d : ℕ}
  {y : (Fin k → ℕ) →₀ ℝ}

theorem sumA_uniform :
    ∃ A : ℝ, 0 < A ∧ ∀ W N : ℕ, 0 < W → W ≤ N → 1 ≤ log N →
      sumA W N ≤ A * ((W.totient:ℝ) / W * log N) := by
  obtain ⟨K,hK,h₁⟩ := moment_sum_le
  obtain ⟨C,hC,h₂⟩ := coprime_harmonic_le
  refine ⟨K*C*2,by positivity,?_⟩
  intro W N hW hN hl
  have he := h₂ W N hW (by exact_mod_cast hW.trans_le hN) fun p hp =>
    Nat.cast_le.mpr ((Nat.le_of_dvd hW (Nat.mem_primeFactors.mp hp).2.1).trans hN)
  have hh : 0 ≤ coprimeReciprocalSum W N := sum_nonneg fun _ _ => by positivity
  apply (sumA_le_momentSum_mul_coprimeReciprocalSum W N).trans
  apply (mul_le_mul (h₁ W _) he hh hK.le).trans
  calc
    _ ≤ K * (C * W.totient / W * (2 * log N)) := by gcongr; linarith
    _ = _ := by ring

theorem sumA_sieve_modulus :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      sumA (sieveModulus N) N ≤ A * (((sieveModulus N).totient:ℝ) / sieveModulus N * log N) := by
  obtain ⟨A,hA,h⟩ := sumA_uniform
  refine ⟨A,hA,?_⟩
  have hl : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num)
  have hs := (hsmall.comp hl).eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [lem_W_size,hs,hl.eventually (eventually_ge_atTop 1)] with N hw hs hl'
  apply h _ _ W_pos _ hl'
  simp only [Function.comp_apply,one_mul,add_zero] at hs
  rw [div_le_one (by linarith : 0 < log N)] at hs
  exact Nat.cast_le.mp (hw.trans (hs.trans (log_le_self (Nat.cast_nonneg _))))

theorem totient_loss (m : ℕ) : m ≤ 2^m.primeFactors.card * m.totient := by
  let P := m.primeFactors
  have hp : 0 < ∏ p ∈ P, (p-1) := prod_pos fun p hm =>
    Nat.sub_pos_of_lt (Nat.mem_primeFactors.mp hm).1.one_lt
  have h : (∏ p ∈ P, p) ≤ 2^P.card * (∏ p ∈ P, (p-1)) := by
    rw [← prod_const,← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hm => by
      have := (Nat.mem_primeFactors.mp hm).1.two_le
      omega
  apply (Nat.mul_le_mul_right_iff hp).mp
  calc
    _ = m.totient * ∏ p ∈ P, p := (Nat.totient_mul_prod_primeFactors m).symm
    _ ≤ m.totient * (2^P.card * (∏ p ∈ P, (p-1))) := Nat.mul_le_mul_left _ h
    _ = _ := by unfold P; ring

theorem Rough.divisor_loss (hr : Rough (∏ t ∈ H, (n+t)) ((n:ℝ)^ε))
    (he : 0 < ε) (hn : 2 ≤ n) (hH : H.sup id ≤ n) (ht : t ∈ H) (hd : d ∣ n+t) :
    (d:ℝ) ≤ 2^⌈2/ε⌉₊ * d.totient := by
  have ht' : t ≤ n := (le_sup (f := id) ht).trans hH
  have hp : 0 < n+t := by omega
  have hu : n+t ≤ n^2 := by nlinarith
  have hs : Rough (n+t) ((n:ℝ)^ε) := fun p hpr hpd =>
    hr p hpr (hpd.trans (dvd_prod_of_mem (fun t => n+t) ht))
  have hc := (card_le_card (Nat.primeFactors_mono hd hp.ne')).trans
    (hs.primeFactors_card he hn hp hu)
  exact_mod_cast (totient_loss d).trans
    (Nat.mul_le_mul_right d.totient (Nat.pow_le_pow_right (by decide) hc))

theorem Sset_of_divisor {x r : ℕ} (hx : x ∈ Sset W R) (hr : r ∣ x) :
    r ∈ Sset W R := by
  obtain ⟨hxr,hs,hc⟩ := mem_filter.mp hx
  have hpos : 0 < x := (mem_Icc.mp hxr).1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hr hpos,
    (Nat.le_of_dvd hpos hr).trans (mem_Icc.mp hxr).2⟩,hs.squarefree_of_dvd hr,
    Nat.Coprime.of_dvd_left hr hc⟩

theorem Rough.one_sum (hr : Rough (∏ t ∈ H, (n+t)) ((n:ℝ)^ε))
    (he : 0 < ε) (hn : 2 ≤ n) (hH : H.sup id ≤ n) (ht : t ∈ H)
    (hd : d ∣ n+t) (W N : ℕ) :
    (∑ x ∈ (Sset W N).filter (fun x => d ∣ x), (d:ℝ)/x.totient) ≤
      2^⌈2/ε⌉₊ * sumA W N := by
  let S := (Sset W N).filter fun x => d ∣ x
  have hs : S.image (· / d) ⊆ Sset W N := by
    intro r h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact Sset_of_divisor (mem_filter.mp hx).1 (Nat.div_dvd_of_dvd (mem_filter.mp hx).2)
  have hi : Set.InjOn (· / d) (S : Set ℕ) := by
    intro x hx y hy h
    exact (Nat.mul_div_cancel' (mem_filter.mp hx).2).symm.trans
      ((congrArg (d * ·) h).trans (Nat.mul_div_cancel' (mem_filter.mp hy).2))
  have hl := hr.divisor_loss he hn hH ht hd
  calc
    _ ≤ ∑ x ∈ S, 2^⌈2/ε⌉₊ * (1 / ((x/d).totient:ℝ)) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hx,hdx⟩ := mem_filter.mp hx
      have hsf := (mem_filter.mp hx).2.1
      have hm : Nat.Coprime d (x/d) := Nat.coprime_of_squarefree_mul
        (by rwa [Nat.mul_div_cancel' hdx])
      have heq : x.totient = d.totient * (x/d).totient := by
        rw [← Nat.totient_mul hm, Nat.mul_div_cancel' hdx]
      have hpos : 0 < (d.totient:ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hd (by omega))
      rw [heq,Nat.cast_mul,← div_div,mul_one_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hpos).mpr hl) (by positivity)
    _ = 2^⌈2/ε⌉₊ * ∑ r ∈ S.image (· / d), 1 / (r.totient:ℝ) := by
      rw [sum_image hi,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)) (by positivity)

theorem permissible_Sset {r : Fin k → ℕ} (hy : y.HasPermissibleSupport R W)
    (hR : R ≤ N) (hr : r ∈ y.support) (i : Fin k) : r i ∈ Sset W N := by
  have hr' := Finsupp.mem_support_iff.mp hr
  have hd := dvd_prod_of_mem r (mem_univ i)
  have hp := (hy.squarefree_prod_of_ne_zero hr').ne_zero
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (hy.ne_zero_of_ne_zero hr' i),?_⟩,
    hy.squarefree_of_ne_zero hr' i, (hy.coprime_prod_W_of_ne_zero hr').of_dvd_left hd⟩
  rw [Nat.floor_natCast]
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hp) hd).trans
    ((hy.prod_lt_R_of_ne_zero hr').trans hR)

theorem yToL_divisor_sum (hy : y.HasPermissibleSupport R W) (hR : R ≤ N)
    (hB : 0 ≤ B) (hb : ∀ r, |y r| ≤ B) (d : Fin k → ℕ) :
    |yToL y d| ≤ B *
      (∏ i, ∑ x ∈ (Sset W N).filter (fun x => d i ∣ x), (d i:ℝ)/x.totient) := by
  let S (i : Fin k) := (Sset W N).filter (fun x => d i ∣ x)
  let U := y.support.filter fun r => ∀ i, d i ∣ r i
  have hu : U ⊆ Fintype.piFinset S := by
    intro r hr
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
    exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr
      ⟨permissible_Sset hy hR h₁ i,h₂ i⟩
  let M := ((∏ i, ArithmeticFunction.moebius (d i) * (d i:ℤ) : ℤ):ℝ)
  have hM : |M| ≤ ∏ i, (d i:ℝ) := by
    unfold M
    rw [Int.cast_prod,abs_prod]
    refine prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
    rw [Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d i))
  rw [yToL_apply hy,Finsupp.sum,← sum_filter,mul_sum]
  rw [prod_univ_sum S (fun i x => (d i:ℝ)/x.totient)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ r ∈ U, B * ∏ i, (d i:ℝ)/(r i).totient)
  · apply sum_le_sum
    intro r _
    change |M * (y r / ((∏ i, (r i).totient : ℕ):ℝ))| ≤ _
    rw [abs_mul,abs_div,Nat.abs_cast,prod_div_distrib,Nat.cast_prod]
    rw [← mul_div_assoc,← mul_div_assoc,mul_comm B]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hM (hb r) (abs_nonneg _) (prod_nonneg fun _ _ => Nat.cast_nonneg _))
      (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  rw [mul_sum]
  exact sum_le_sum_of_subset_of_nonneg hu
    (fun _ _ _ => mul_nonneg hB (prod_nonneg fun _ _ => by positivity))

theorem Rough.yToL_bound (hr : Rough (∏ t ∈ H, (n+t)) ((n:ℝ)^ε))
    (he : 0 < ε) (hn : 2 ≤ n) (hH : H.sup id ≤ n)
    (h : Fin k → ℕ) (hh : ∀ i, h i ∈ H)
    (hy : y.HasPermissibleSupport R W) (hR : R ≤ N)
    (hB : 0 ≤ B) (hb : ∀ r, |y r| ≤ B)
    (hA : sumA W N ≤ A * ((W.totient:ℝ) / W * log N))
    {d : Fin k → ℕ} (hd : ∀ i, d i ∣ n+h i) :
    |yToL y d| ≤ (2^⌈2/ε⌉₊ * A)^k * B * ((W.totient:ℝ) / W * log N)^k := by
  refine (yToL_divisor_sum hy hR hB hb d).trans ?_
  rw [mul_comm _ B,mul_assoc,← mul_pow,mul_assoc]
  conv => rhs; arg 2; rw [← Fintype.card_fin k,← card_univ,← prod_const]
  apply mul_le_mul_of_nonneg_left _ hB
  exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ => by positivity)
    fun i _ => (hr.one_sum he hn hH (hh i) (hd i) W N).trans
      (mul_le_mul_of_nonneg_left hA (by positivity))


def maynardCap (ε : ℝ) (k : ℕ) (B A : ℝ) :=
  (((2:ℝ)^⌈2/ε⌉₊)^k * ((2^⌈2/ε⌉₊ * A)^k * B))^2

theorem maynardCap_pos (ε : ℝ) (k : ℕ) (hb : 0 < B) (ha : 0 < A) :
    0 < maynardCap ε k B A := by unfold maynardCap; positivity

theorem Rough.tupleWeight_cap (hr : Rough (∏ t ∈ H, (n+t)) ((n:ℝ)^ε))
    (he : 0 < ε) (hn : 2 ≤ n) (hH : H.sup id ≤ n)
    (h : Fin k → ℕ) (hh : ∀ i, h i ∈ H)
    (hy : y.HasPermissibleSupport R W) (hR : R ≤ N)
    (hB : 0 ≤ B) (hb : ∀ r, |y r| ≤ B)
    (hA : sumA W N ≤ A * ((W.totient:ℝ) / W * log N))
    (D : Finset (Fin k → ℕ)) :
    tupleWeight h D (yToL y) n ≤
      maynardCap ε k B A * (((W.totient:ℝ) / W * log N)^k)^2 := by
  let F := fun d : Fin k → ℕ => if ∀ i, d i ∣ n+h i then yToL y d else 0
  let C := (2^⌈2/ε⌉₊ * A)^k * B * ((W.totient:ℝ) / W * log N)^k
  have hC : 0 ≤ C := by
    have h₀ : 0 ≤ sumA W N := sum_nonneg fun _ _ => by positivity
    unfold C
    rw [mul_comm _ B,mul_assoc,← mul_pow,mul_assoc]
    exact mul_nonneg hB (pow_nonneg (mul_nonneg (by positivity) (h₀.trans hA)) _)
  have hs (d : Fin k → ℕ) (_ : d ∈ D) (hd : F d ≠ 0) :
      ∀ i, d i ∣ n+h i ∧ Squarefree (d i) := by
    rw [show F d = _ from rfl,ite_ne_right_iff] at hd
    exact fun i => ⟨hd.1 i,squarefree_of_yToL_ne_zero hd.2 i⟩
  have hf (d : Fin k → ℕ) (_ : d ∈ D) : |F d| ≤ C := by
    unfold F
    split
    · exact hr.yToL_bound he hn hH h hh hy hR hB hb hA (by assumption)
    · rwa [abs_zero]
  refine (hr.square_bound he hn hH h hh D F hC hs hf).trans_eq ?_
  rw [Fintype.card_fin,maynardCap,← mul_pow]
  unfold C
  simp only [mul_assoc]

theorem tupleWeight_cap_eventually (H : Finset ℕ) (he : 0 < ε) (h : Fin k → ℕ)
    (hh : ∀ i, h i ∈ H) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ n ∈ dyadic N, roughAt H ε n →
      ∀ {R : ℕ} {y : (Fin k → ℕ) →₀ ℝ}, y.HasPermissibleSupport R (sieveModulus N) →
      R ≤ N → (∀ r, |y r| ≤ B) → ∀ D : Finset (Fin k → ℕ),
      tupleWeight h D (yToL y) n ≤
        C * ((((sieveModulus N).totient:ℝ) / sieveModulus N * log N)^k)^2 := by
  obtain ⟨A,hA,ht⟩ := sumA_sieve_modulus
  refine ⟨maynardCap ε k B A,maynardCap_pos ε k hB hA,?_⟩
  filter_upwards [ht,eventually_ge_atTop 2,eventually_ge_atTop (H.sup id)] with N hN h₂ h₃
  intro n hn hr R y hy hR hb D
  have hle : N ≤ n := Nat.le_of_succ_le (mem_Icc.mp hn).1
  exact Rough.tupleWeight_cap hr he (h₂.trans hle) (h₃.trans hle) h hh hy hR hB.le hb hN D

end Progressions.Twins
