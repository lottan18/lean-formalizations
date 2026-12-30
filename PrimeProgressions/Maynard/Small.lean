import Maynard.Range
import Maynard.First
import Maynard.Cap

/-! The loss from shifts divisible by a small prime, in the normalization
of the first and second moments. This is the additional estimate for the
lower bound cited as Theorem B, independent of the transference proof. -/
open Filter Finset Real PrimeGaps
open scoped Classical ContDiff
noncomputable section
namespace Progressions.Twins
variable {k N p b : ℕ} {a ε C : ℝ}
  {F : EuclideanSpace ℝ (Fin k) → ℝ} {h : Fin k → ℕ}

abbrev coeffs (N : ℕ) (a : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) :=
  l₀ ((N:ℝ)^a) (sieveModulus N) F

abbrev weights (h : Fin k → ℕ) (a : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) (N n : ℕ) :=
  PrimeGaps.weight h (coeffs N a F) n

lemma weights_nonneg (h : Fin k → ℕ) (a : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (N n : ℕ) : 0 ≤ weights h a F N n := sq_nonneg _

lemma cast_class {W : ℕ} (hb : b < W) (n : ℕ) :
    ((n : ZMod W) = (b : ZMod W)) ↔ n % W = b := by
  rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt hb]

lemma small_ratio (hn : 2 ≤ N) (hp : p.Prime) (he : ε ≤ 1)
    (hsize : (p:ℝ) ≤ (2*(N:ℝ))^ε) : log p / log N + 1/(p:ℝ) ≤ 3 := by
  have hN : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hP : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hl : 0 < log N := log_pos (by linarith)
  have hs : (p:ℝ) ≤ (N:ℝ)^2 := by
    apply hsize.trans
    refine (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2*(N:ℝ)) he).trans ?_
    rw [rpow_one]
    nlinarith
  have ht := log_le_log (by linarith : (0:ℝ) < p) hs
  rw [Real.log_pow] at ht
  have h₂ : log p / log N ≤ 2 := (div_le_iff₀ hl).mpr (by norm_num at ht; exact ht)
  have h₃ : 1/(p:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : (0:ℝ) < p)).mpr (by linarith)
  linarith

lemma norm_slice {R W : ℕ} {y : (Fin k → ℕ) →₀ ℝ} (i : Fin k)
    (hC : 0 ≤ C) (hb : ∀ r ∈ Slice.away (permissibleSupport k R W) p,
      |Slice.slice p i y r| ≤ C) :
    (lToY (yToL (Slice.slicedY p i R W y))).maxRealAbs ≤ C := by
  apply Finsupp.maxRealAbs_le_iff.mpr
  intro r
  rw [lToY_yToL, Slice.slicedY, Finsupp.indicator_apply]
  split_ifs with ht hm
  · exact hb r hm
  all_goals simpa using hC


theorem small_loss (hk : 2 ≤ k) (hadm : GPYSieveS1.IsAdmissible h)
    (ha : 0 < a) (ha' : a < 1/2)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : Function.support F ⊆ 𝓡 k)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
      ∀ b ∈ allowed (univ.image h) (sieveModulus N),
      (∑ n ∈ discarded (univ.image h) ε N with n % sieveModulus N = b,
          weights h a F N n) ≤ δ * massScale k (sieveModulus N) N := by
  obtain ⟨B,hB,hsm⟩ := Slice.smooth_slice_bound hF hs ha
  obtain ⟨C,hC,hmain⟩ := maynard_first_upper hk h hadm ha ha'
  let β := a + 1/2
  have hab : 2*a < β := by unfold β; linarith
  have hβ : β < 1 := by unfold β; linarith
  have herror := l1_square_bound hk ha ha' hab (by positivity : 0 < B*3)
  obtain ⟨ε,he,he',ht⟩ := exists_residue_loss_below h sieveLevel_grows
    (by positivity : 0 < C*B^2) hd hβ (massScale_grows k hβ) zero_lt_one
  refine ⟨ε,he,?_⟩
  filter_upwards [ht,herror,hmain,eventually_ge_atTop 2,
    sieveLevel_grows.eventually (eventually_ge_atTop (univ.sup h))] with N hl herr hu hn hw
  intro b hb
  apply hl b hb _ (fun n _ => weights_nonneg _ _ _ _ _)
  intro i p hp hwp hsize
  have hwp' : ¬p ∣ sieveModulus N :=
    fun h => hwp.not_ge (Nat.le_floor (hp.dvd_W_iff_le_D₀.mp h))
  have hh (j : Fin k) : h j < p :=
    ((le_sup (f:=h) (mem_univ j)).trans hw).trans_lt hwp
  let y := y₀ ((N:ℝ)^a) (sieveModulus N) F
  let lam := yToL (Slice.slicedY p i ⌊(N:ℝ)^a⌋₊ (sieveModulus N) y)
  have hlm : lam.HasPermissibleSupport ⌊(N:ℝ)^a⌋₊ (sieveModulus N) :=
    (Slice.slicedY_mem p i).yToL
  have ht' : (lToY lam).maxRealAbs ≤ B*(log p / log N + 1/(p:ℝ)) := by
    have hn' := log_natCast_nonneg N
    have hp' := log_natCast_nonneg p
    exact norm_slice i (by positivity) (hsm hn hp hwp' i)
  have he' := herr lam hlm (ht'.trans (mul_le_mul_of_nonneg_left
    (small_ratio hn hp he'.le hsize) hB.le))
  have hx := hu lam hlm (b : ZMod (sieveModulus N)) (class_gcd hb)
  unfold S₁ at hx
  simp_rw [cast_class (allowed_mem.mp hb).1] at hx
  have hym : y.HasPermissibleSupport ⌊(N:ℝ)^a⌋₊ (sieveModulus N) := hasPermissibleSupport_y₀
  apply (Slice.per_prime (N:=N) hym hadm.1.injective hp hwp' hh i b).trans
  apply add_le_add _ he'
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply hx.trans
  have hmass := massScale_pos k (W_pos (N:=N)) (show 1 < N by omega)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (lToY lam).maxRealAbs_nonneg ht' 2) hC.le) hmass.le).trans_eq
  unfold massScale L
  ring

