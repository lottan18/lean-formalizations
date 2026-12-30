import Maynard.Slice
import Maynard.Smooth
import Progressions.TwinNormalize
import Progressions.TwinLoss
import Progressions.Scales
import PrimeGapsTheory.Sieve.S1.Expansion
import PrimeGapsTheory.Discrete.MaxRealAbs

open Filter Finset Real PrimeGaps
open scoped Classical
noncomputable section
namespace Progressions.Twins
variable {k N W b : ℕ} {β a : ℝ}

abbrev sieveLevel (N : ℕ) := ⌊D₀ (N:ℝ)⌋₊

lemma sieveLevel_grows : Tendsto sieveLevel atTop atTop := by
  apply tendsto_atTop.2
  intro u
  filter_upwards [(D0_tendsto_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (u:ℝ))] with N h
  exact Nat.le_floor h

lemma class_gcd {h : Fin k → ℕ} (hb : b ∈ allowed (univ.image h) W) (i : Fin k) :
    (((b : ZMod W).val:ℤ) + h i).gcd W = 1 := by
  have hb' := allowed_mem.mp hb
  rw [ZMod.val_natCast_of_lt hb'.1,← Nat.cast_add,Int.gcd_natCast_natCast]
  exact (Nat.coprime_of_dvd (fun p hp hd => hb'.2 p hp hd (h i) (mem_image_of_mem _ (mem_univ i)))).symm

lemma massScale_grows (k : ℕ) (hβ : β < 1) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^((1+β)/2) ≤ massScale k (sieveModulus N) N := by
  let s := 1 - (1+β)/2
  have hs : 0 < s := by unfold s; linarith
  filter_upwards [lem_W_size,log_large 1,log_small (2*(k+1)) hs zero_lt_one,
    eventually_gt_atTop 1] with N hW hl hlog hN
  let M := sieveModulus N
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr W_pos
  have ht : 1 ≤ (M.totient:ℝ) := one_le_totient_W
  have hn : (0:ℝ) < N := by positivity
  have he : (M:ℝ)^(k+1) ≤ (N:ℝ)^s := by
    rw [one_mul,pow_mul] at hlog
    apply le_trans _ hlog
    exact pow_le_pow_left₀ hm.le (hW.trans (pow_le_pow_left₀
      (log_nonneg hl.le) (log_le_self (by linarith)) 2)) _
  have hu : (N:ℝ)^((1+β)/2) * (M:ℝ)^(k+1) ≤ N := by
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (N:ℝ)^((1+β)/2))).trans
    rw [← rpow_add hn,show (1+β)/2 + s = 1 by unfold s; ring,Real.rpow_one]
  unfold massScale L
  change _ ≤ (N:ℝ)/M * (((M.totient:ℝ)/M) * log N)^k
  rw [← mul_div_right_comm (M.totient:ℝ),div_pow,div_mul_div_comm,← pow_succ']
  exact (le_div_iff₀ (by positivity)).mpr
    (hu.trans (le_mul_of_one_le_right hn.le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le ht hl.le))))

lemma error_absorbed (k : ℕ) (ha : 0 < a) (hab : 2*a < β) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop,
      2 * (D * (N:ℝ)^a * (log ((N:ℝ)^a))^(2*k))^2 ≤ (N:ℝ)^β := by
  let B := 2*D^2*(a^(2*k))^2
  have hB : 0 < B := by unfold B; positivity
  filter_upwards [eventually_gt_atTop 0, log_small ((2*k)*2) (sub_pos.mpr hab)
    (inv_pos.mpr hB)] with N hn hl
  have hN : (0:ℝ) < N := by positivity
  calc
    _ = (B*(N:ℝ)^(2*a)) * log N ^ (2*k*2) := by
      rw [Real.log_rpow hN,show 2*a = a * (↑(2:ℕ):ℝ) by push_cast; ring,
        Real.rpow_mul_natCast hN.le,pow_mul (log N),mul_pow a]
      unfold B
      ring
    _ ≤ B*(N:ℝ)^(2*a) * (B⁻¹ * (N:ℝ)^(β-2*a)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hB.ne',one_mul,← Real.rpow_add hN,
        add_sub_cancel]

lemma l1_square_bound (hk : 2 ≤ k) (ha : 0 < a) (ha' : a < 1/2)
    (hab : 2*a < β) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ lam : (Fin k → ℕ) →₀ ℝ,
    lam.HasPermissibleSupport ⌊(N:ℝ)^a⌋₊ (sieveModulus N) →
    (lToY lam).maxRealAbs ≤ B →
    2 * (∑ d ∈ lam.support, |lam d|)^2 ≤ (N:ℝ)^β := by
  let θ := 1/2+a
  let δ := θ/2-a
  have ht : θ ∈ Set.Ioo (0:ℝ) 1 := by unfold θ; constructor <;> linarith
  have hd : δ ∈ Set.Ioo (0:ℝ) (θ/2) := by unfold δ θ; constructor <;> linarith
  obtain ⟨C,hC,X,h⟩ := GPYSieveS1.lem_l1_bound hk θ δ ht hd
  rw [show θ/2-δ = a by unfold δ; ring] at h
  filter_upwards [error_absorbed k ha hab (mul_pos hC hB),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X)] with N he hn
  intro lam hl hb
  refine le_trans ?_ he
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
  apply (h _ hn lam hl lam.support (fun d => Finsupp.mem_support_iff.mpr)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb hC.le) (by positivity)) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)

