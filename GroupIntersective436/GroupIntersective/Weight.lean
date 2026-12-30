import GroupIntersective.WeylApprox

/-! Section 8. The symmetric weight as a finite sum of point
masses, its Fourier formula (8.9), and the bound (8.12). -/
noncomputable section
open Real Polynomial Finset GroupIntersective.Sieve
open scoped Classical ComplexConjugate
namespace GroupIntersective

def siftedBox (f : ℤ[X]) (U Y : ℝ) := (box Y).filter (W f U)

def J (f : ℤ[X]) (U : ℝ) := ∏ p ∈ smallPrimes U, (localFactor f p)⁻¹

theorem J_pos {f : ℤ[X]} (hf : 2 ≤ f.natDegree) (U : ℝ) : 0 < J f U :=
  prod_pos fun _ hp => inv_pos.mpr (localFactor_pos hf (mem_smallPrimes.mp hp).1)

def phaseSum (f : ℤ[X]) (U Y β : ℝ) (a : ℤ → ℝ) : ℂ :=
  ∑ n ∈ siftedBox f U Y, (a n:ℂ) * e (β * (f.eval n:ℤ))

def Dweight (f : ℤ[X]) (n : ℤ) := evalR f.derivative (n:ℝ)
def smoothD (w : ℝ → ℝ) (f : ℤ[X]) (X : ℝ) (n : ℤ) :=
  Dweight f n * w ((f.eval n:ℤ) / X)

def weight (w : ℝ → ℝ) (f : ℤ[X]) (U X Y : ℝ) (m : ℤ) : ℝ :=
  J f U * ∑ n ∈ siftedBox f U Y,
    ((if m = f.eval n then smoothD w f X n else 0) +
      if m = -f.eval n then smoothD w f X n else 0)

def weightHat (w : ℝ → ℝ) (f : ℤ[X]) (U X Y θ : ℝ) :=
  fourierSum (Icc (-⌊X⌋) ⌊X⌋) (fun m => (weight w f U X Y m:ℂ)) θ

theorem weight_even (w : ℝ → ℝ) (f : ℤ[X]) (U X Y : ℝ) (m : ℤ) :
    weight w f U X Y (-m) = weight w f U X Y m := by
  unfold weight
  congr 1
  exact sum_congr rfl fun n _ => by simp only [neg_eq_iff_eq_neg,neg_neg]; rw [add_comm]

theorem e_neg (t : ℝ) : e (-t) = conj (e t) := by
  simp only [e,← Complex.exp_conj,Complex.ofReal_neg,map_mul,Complex.conj_ofReal,
    Complex.conj_I,map_ofNat]
  congr 1
  ring

theorem weightHat_eq (w : ℝ → ℝ) (f : ℤ[X]) (U X Y θ : ℝ)
    (hb : ∀ n ∈ siftedBox f U Y, 0 < f.eval n ∧ ((f.eval n:ℤ):ℝ) ≤ X) :
    weightHat w f U X Y θ =
      2 * (J f U:ℂ) * ((phaseSum f U Y (-θ) (smoothD w f X)).re:ℂ) := by
  let A := siftedBox f U Y
  let B := Icc (-⌊X⌋) ⌊X⌋
  let d := smoothD w f X
  let P := fun m n : ℤ =>
    (((if m = f.eval n then d n else 0) + (if m = -f.eval n then d n else 0):ℝ):ℂ)
      * e (-(m:ℝ)*θ)
  let F := fun n : ℤ => (d n:ℂ) * e (-θ * (f.eval n:ℤ))
  have hpair : ∀ n ∈ A, ∑ m ∈ B, P m n = F n + conj (F n) := by
    intro n hn
    obtain ⟨hpos,ht⟩ := hb n hn
    have hu := Int.le_floor.mpr ht
    have h1 : f.eval n ∈ B := mem_Icc.mpr (by omega)
    have h2 : -f.eval n ∈ B := mem_Icc.mpr (by omega)
    simp only [P,Complex.ofReal_add,apply_ite Complex.ofReal,Complex.ofReal_zero,
      add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',if_pos h1,if_pos h2,
      F,map_mul,Complex.conj_ofReal,← e_neg,Int.cast_neg]
    ring_nf
  have he : weightHat w f U X Y θ = (J f U:ℂ) * ∑ n ∈ A, ∑ m ∈ B, P m n := by
    rw [sum_comm (s:=A)]
    unfold weightHat fourierSum weight
    simp only [Complex.ofReal_mul,Complex.ofReal_sum,mul_sum,Finset.sum_mul,mul_assoc,A,B,P,d]
  rw [he,sum_congr rfl hpair,sum_add_distrib,← map_sum,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  unfold phaseSum
  dsimp [F,A,d]
  ring

theorem mem_siftedBox {f : ℤ[X]} {U Y : ℝ} {n : ℤ} (hn : n ∈ siftedBox f U Y) :
    (n:ℝ) ∈ Set.Icc 1 Y := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hn).1
  exact ⟨by exact_mod_cast h1,Int.le_floor.mp h2⟩

theorem evalR_int (f : ℤ[X]) (n : ℤ) : evalR f n = (f.eval n:ℤ) := by
  simpa [evalR] using (aeval_algebraMap_apply_eq_algebraMap_eval (R:=ℤ) (A:=ℝ) n f)

variable {h : ℤ[X]} (hi : IsIntersective h) (hs : PositiveShape h)

include hs in
theorem equation_8_9 {ℓ : ℕ} (hℓ : 0 < ℓ) {X Y : ℝ}
    (he : evalR (auxiliary hi ℓ) Y = X) (U θ : ℝ) (w : ℝ → ℝ) :
    let f := auxiliary hi ℓ
    weightHat w f U X Y θ =
      2 * (J f U:ℂ) * ((phaseSum f U Y (-θ) (smoothD w f X)).re:ℂ) := by
  intro f
  apply weightHat_eq
  intro n hn
  have ht := mem_siftedBox hn
  rw [← evalR_int,← he]
  have hp : 0 < evalR f n := (equation_4_4 hi hs hℓ ht.1).1
  rw [evalR_int] at hp
  exact ⟨by exact_mod_cast hp,evalR_mono ht.2
    (fun x hx => (equation_4_4 hi hs hℓ (ht.1.trans hx.1)).2.1.le)⟩

include hs in
theorem equation_8_12 {ℓ : ℕ} (hℓ : 0 < ℓ) {X Y : ℝ} (hY : 2 ≤ Y)
    (he : evalR (auxiliary hi ℓ) Y = X) (U β : ℝ) :
    let f := auxiliary hi ℓ
    ‖phaseSum f U Y β (Dweight f)‖ ≤ 4*(h.natDegree:ℝ)^2*X := by
  intro f
  have hy : 0 < Y := by linarith
  have hx : 0 < X := he ▸ (equation_4_4 hi hs hℓ (t:=Y) (by linarith)).1
  unfold phaseSum
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _ ∈ siftedBox f U Y, 4*(h.natDegree:ℝ)^2*(X/Y))
  · apply sum_le_sum
    intro n hn
    have ht := mem_siftedBox hn
    have hp : 0 < Dweight f n := (equation_4_4 hi hs hℓ ht.1).2.1
    rw [norm_mul,e_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,← he]
    obtain ⟨ha,hb⟩ := equation_8_11 hi hs hℓ hY ht
    exact ha.trans hb
  · rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
      (card_filter_le _ _)).trans (box_card_le hy.le)) (by positivity)).trans_eq
    field_simp

end GroupIntersective
