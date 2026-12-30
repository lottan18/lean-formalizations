import FunctionFieldBourgain.Fourier

/-! Haar orthogonality and Plancherel for cylinder functions. The normalized
average over the first L digits is exactly Haar integration on functions
depending only on those digits. For every finitely supported test function
these formulas hold at all sufficiently large L. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function Filter
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

abbrev Digits (F ι : Type*) (L : ℕ) := ι → Fin L → F

def digitFreq {L : ℕ} (v : Digits F ι L) (i : ι) : Torus F :=
  ∑ j : Fin L, v i j • lcoeff F (j:ℕ)

omit [Fintype F] in
theorem digit_eval {L : ℕ} (v : Digits F ι L) (x : ι → F[X]) :
    dotResidue (digitFreq v) x = ∑ i, ∑ j : Fin L, v i j * (x i).coeff (j:ℕ) := by
  simp [dotResidue,digitFreq,LinearMap.sum_apply]

theorem digit_nontrivial {L : ℕ} {x : ι → F[X]}
    (hx : x ∈ rectangle F (fun _ => L)) (h : x ≠ 0) :
    ∃ v : Digits F ι L, phase (digitFreq v) x ≠ 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change x i ≠ 0 at hi
  have hl := mem_ball.mp (Fintype.mem_piFinset.mp hx i)
  rw [degree_eq_natDegree hi] at hl
  let j : Fin L := ⟨(x i).natDegree,WithBot.coe_lt_coe.mp hl⟩
  have hj : (x i).coeff (j:ℕ) ≠ 0 := leadingCoeff_ne_zero.mpr hi
  obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp (traceCharacter_ne_one F)
  let v : Digits F ι L := fun b c => if b=i ∧ c=j then a / (x i).coeff (j:ℕ) else 0
  refine ⟨v,?_⟩
  have he : dotResidue (digitFreq v) x = a := by
    rw [digit_eval,sum_eq_single i]
    · rw [sum_eq_single j]
      · simp [v,div_mul_cancel₀ _ hj]
      · intro k _ hk; simp [v,hk]
      · simp
    · intro b _ hb; simp [v,hb]
    · simp
  rwa [phase,he]

theorem digit_orthogonal {L : ℕ} {x : ι → F[X]} (hx : x ∈ rectangle F (fun _ => L)) :
    ∑ v : Digits F ι L, phase (digitFreq v) x =
      if x = 0 then (Fintype.card (Digits F ι L) : ℂ) else 0 := by
  split
  · rename_i h; simp [h]
  · rename_i h
    let χ : AddChar (Digits F ι L) ℂ := {
      toFun v := phase (digitFreq v) x
      map_zero_eq_one' := by simp [phase,digit_eval]
      map_add_eq_mul' v w := by
        simp only [phase,digit_eval,Pi.add_apply,add_mul,sum_add_distrib,AddChar.map_add_eq_mul] }
    exact AddChar.sum_eq_zero_of_ne_one (ψ:=χ) (AddChar.ne_one_iff.mpr (digit_nontrivial hx h))

theorem support_rectangle {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) :
    ∀ᶠ L in atTop, ∀ x, x ∉ rectangle F (fun _ => L) → g x = 0 := by
  let s := (show (support g).Finite from hg).toFinset
  let N := s.sup (fun x => univ.sup fun i => (x i).natDegree)
  filter_upwards [eventually_gt_atTop N] with L hL x hx
  by_contra h
  apply hx
  have hs : x ∈ s := by simpa [s,Function.mem_support] using h
  apply Fintype.mem_piFinset.mpr
  intro i
  have hh : (x i).natDegree ≤ N :=
    le_trans (le_sup (f:=fun i => (x i).natDegree) (mem_univ i))
      (le_sup (f:=fun x => univ.sup fun i => (x i).natDegree) hs)
  exact mem_ball.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (hh.trans_lt hL)))

theorem inversion {g : (ι → F[X]) → ℂ} {L : ℕ}
    (hs : ∀ x, x ∉ rectangle F (fun _ => L) → g x = 0) {x : ι → F[X]}
    (hx : x ∈ rectangle F (fun _ => L)) :
    ∑ v : Digits F ι L, phase (digitFreq v) x * hat g (digitFreq v) =
      (Fintype.card (Digits F ι L):ℂ) * g x := by
  have ht (α) : hat g α = ∑ y ∈ rectangle F (fun _ => L), g y * phase α (-y) :=
    tsum_eq_sum fun y hy => by simp [hs y hy]
  simp_rw [ht,mul_sum]
  rw [sum_comm,sum_eq_single x]
  · have hh (v : Digits F ι L) :
        phase (digitFreq v) x * (g x * phase (digitFreq v) (-x)) = g x := by
      rw [mul_left_comm,← phase_add,add_neg_cancel,phase_zero,mul_one]
    simp [hh]
  · intro y hy hyx
    have hn : -y ∈ rectangle F (fun _ => L) :=
      Fintype.mem_piFinset.mpr fun i => by simpa using Fintype.mem_piFinset.mp hy i
    have hh := digit_orthogonal (rectangle_add hx hn)
    rw [if_neg (show x + -y ≠ 0 by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hyx.symm)] at hh
    simp_rw [mul_left_comm (phase _ x) (g y),← phase_add]
    rw [← mul_sum,hh,mul_zero]
  · exact fun h => (h hx).elim

theorem plancherel_complex {g : (ι → F[X]) → ℂ} {L : ℕ}
    (hs : ∀ x, x ∉ rectangle F (fun _ => L) → g x = 0) :
    (∑ v : Digits F ι L, (‖hat g (digitFreq v)‖^2 : ℝ)) =
      (Fintype.card (Digits F ι L):ℝ) * ∑ x ∈ rectangle F (fun _ => L), ‖g x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self]
  have ht (α) : starRingEnd ℂ (hat g α) =
      ∑ x ∈ rectangle F (fun _ => L), starRingEnd ℂ (g x) * phase α x := by
    rw [hat,tsum_eq_sum (s:=rectangle F (fun _ => L)) (fun x hx => by simp [hs x hx])]
    simp only [map_sum,map_mul,← phase_neg,neg_neg]
  simp_rw [ht,sum_mul,mul_assoc]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [← mul_sum,inversion hs hx,mul_left_comm]

theorem plancherel {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) :
    ∀ᶠ L in atTop, (∑ v : Digits F ι L, ‖hat g (digitFreq v)‖ₑ^2) =
      (Fintype.card (Digits F ι L):ℝ≥0∞) * mass g := by
  filter_upwards [support_rectangle hg] with L hs
  have hh := congrArg ENNReal.ofReal (plancherel_complex hs)
  rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (by intros; positivity)] at hh
  rw [mass,tsum_eq_sum (s:=rectangle F (fun _ => L)) (fun x hx => by simp [hs x hx])]
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using hh


theorem hat_family_le {κ : Type*} (s : Finset κ) {g : (ι → F[X]) → ℂ}
    {u : κ → (ι → F[X]) → ℂ} (hg : HasFiniteSupport g)
    (hu : ∀ i, HasFiniteSupport (u i)) {C : ℝ≥0∞}
    (h : ∀ α, (∑ i ∈ s, ‖hat (u i) α‖ₑ^2) ≤ C * ‖hat g α‖ₑ^2) :
    (∑ i ∈ s, mass (u i)) ≤ C * mass g := by
  have hh : ∀ᶠ L in atTop, ∀ i ∈ s, (∑ v : Digits F ι L, ‖hat (u i) (digitFreq v)‖ₑ^2) =
      (Fintype.card (Digits F ι L):ℝ≥0∞) * mass (u i) :=
    (eventually_all_finset s).mpr (fun i _ => plancherel (hu i))
  obtain ⟨L,h₁,h₂⟩ := ((plancherel hg).and hh).exists
  have hv := sum_le_sum (fun v (_ : v ∈ (univ : Finset (Digits F ι L))) => h (digitFreq v))
  rw [sum_comm,← mul_sum,h₁,mul_left_comm, sum_congr rfl h₂,← mul_sum] at hv
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast Fintype.card_ne_zero)
    (by finiteness)).mp hv

theorem hat_le {g u : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g)
    (hu : HasFiniteSupport u) {C : ℝ≥0∞}
    (h : ∀ α, ‖hat u α‖ₑ^2 ≤ C * ‖hat g α‖ₑ^2) : mass u ≤ C * mass g := by
  simpa using hat_family_le {()} (u:=fun _ => u) hg (fun _ => hu) (C:=C)
    (fun α => by simpa using h α)

theorem hat_eq {g u : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g)
    (hu : HasFiniteSupport u) (h : ∀ α, hat u α = hat g α) : u = g := by
  have hz := hat_le hg (hu.sub hg) (C:=0) (fun α => by simp [hat_sub hu hg,h])
  rw [zero_mul] at hz
  funext x
  have hv : ‖u x - g x‖ₑ^2 ≤ 0 := (ENNReal.le_tsum (f:=fun x => ‖(u-g) x‖ₑ^2) x).trans hz
  simpa [sub_eq_zero] using hv

end FunctionFieldBourgain
