import Progressions.Detect

open Finset
noncomputable section
namespace Progressions.Repair
open Model
variable {d N : ℕ} [NeZero N]
local notation "G" => Box d N

def clip (x : ℝ) := min 1 (max (-1) x)

theorem clip_bound (x : ℝ) : |clip x| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem project {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) :
    0 ≤ (x-clip y)*(clip y-y) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  unfold clip
  rcases le_total y (-1) with h|h
  · rw [max_eq_left h,min_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    exact mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)
  rw [max_eq_right h]
  rcases le_total y 1 with h'|h'
  · rw [min_eq_right h',sub_self,mul_zero]
  rw [min_eq_left h']
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu) (sub_nonpos.mpr h')

theorem last_scalar {b x : ℝ} (hb : 0 < b) (hx : |x| ≤ 1) (y : ℝ) :
    (x-clip (1/b*y))*y ≤ 2*b := by
  have h := project hx (1/b*y)
  set z := clip (1/b*y)
  have hv : |z| ≤ 1 := clip_bound _
  have hd : |x-z| ≤ 2 := abs_le.mpr (by
    have hu := abs_le.mp hx
    have := abs_le.mp hv
    constructor <;> linarith)
  have ht : (x-z)*z ≤ 2*1 := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul hd hv (abs_nonneg _) (by norm_num))
  have hh : 0 ≤ (x-z)*(b*z-y) := by
    rw [show b*z-y = b*(z-1/b*y) by field_simp, mul_left_comm]
    exact mul_nonneg hb.le h
  nlinarith [mul_le_mul_of_nonneg_left ht hb.le]

variable {D T : Box d N → ℝ} {a b : ℝ}

theorem find_scalar (hb : 0 < b) (hD : unit D) (h0 : 0 ≤ pair D T) :
    ∃ t ∈ Set.Icc 0 (1/b), 0 ≤ pair (fun x => D x - clip (t*T x)) T ∧
      pair (fun x => D x - clip (t*T x)) T ≤ 2*b := by
  let f := fun t : ℝ => pair (fun x => D x - clip (t*T x)) T
  have hf : Continuous f := by unfold f pair clip mass; fun_prop
  have hz : 0 ≤ f 0 := by simpa [f,clip] using h0
  have ht : 0 ≤ 1/b := by positivity
  rcases le_total 0 (f (1/b)) with h|h
  · refine ⟨_,⟨ht,le_rfl⟩,h,?_⟩
    exact (mass_mono (fun x => last_scalar hb (hD x) (T x))).trans_eq (mass_const _)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' ht hf.continuousOn (show (0:ℝ) ∈
    Set.Icc (f (1/b)) (f 0) from ⟨h,hz⟩)
  exact ⟨t,ht,he.ge,he.le.trans (by positivity)⟩

theorem clip_error (hb : 0 < b) (hD : unit D) (hl : a ≤ pair D D)
    (hs : ∀ f, unit f → a ≤ pair f D → b < pair f T) :
    ∃ t ∈ Set.Icc 0 (1/b),
      mass (fun x => (D x - clip (t*T x))^2) ≤ 2*a := by
  obtain ⟨t,ht,hlo,hhi⟩ := find_scalar hb hD (hb.trans (hs _ hD hl)).le
  let e := fun x => D x - clip (t*T x)
  have hunit : unit (fun x => e x / 2) := by
    intro x
    have hu := abs_le.mp (hD x)
    have hv := abs_le.mp (clip_bound (t*T x))
    unfold e
    exact abs_le.mpr (by constructor <;> linarith)
  have hsmall : pair e D ≤ 2*a := by
    have he (U : G → ℝ) : pair (fun x => e x / 2) U = pair e U / 2 := by
      simp only [pair,div_mul_eq_mul_div,mass_div]
    change pair e T ≤ _ at hhi
    by_contra! hh
    have hv := hs _ hunit (by rw [he]; linarith)
    rw [he] at hv
    linarith
  refine ⟨t,ht,?_⟩
  have hp (x : G) : (D x - clip (t*T x))^2 ≤ e x * D x - t*(e x*T x) := by
    unfold e
    nlinarith [project (hD x) (t*T x)]
  apply (mass_mono hp).trans
  rw [mass_sub,mass_smul]
  exact (sub_le_self _ (mul_nonneg ht.1 hlo)).trans hsmall

end Progressions.Repair
