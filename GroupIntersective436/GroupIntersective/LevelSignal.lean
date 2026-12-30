import GroupIntersective.ArithmeticSlices

/-! Modulation and translation into [N_b] after (12.7). -/
noncomputable section
open Real Finset
namespace GroupIntersective.Sparse
variable {R : ℕ} [NeZero R] {X : ℝ} {A : Finset ℤ}

def start (_X : ℝ) {R : ℕ} (b : ZMod R) := ⌊((0:ℝ)-representative b)/R⌋
def length (X : ℝ) {R : ℕ} (b : ZMod R) := (slice (box X) b).card
def signal (A : Finset ℤ) (X ξ : ℝ) {R : ℕ} (b : ZMod R) (x : ℤ) :=
  if start X b+x ∈ slice A b then e (-(x:ℝ)*(R*ξ)) else 0

omit [NeZero R] in
theorem signal_bound (A : Finset ℤ) (X ξ : ℝ) (b : ZMod R) (x : ℤ) :
    ‖signal A X ξ b x‖ ≤ 1 := by unfold signal; split <;> simp [e_norm]

theorem slice_interval (b : ZMod R) : slice (box X) b = Sieve.scaledI 0 X R (representative b) := by
  ext m
  rw [mem_slice,Sieve.mem_scaledI (NeZero.pos R),box_spanI]
  rfl

theorem translate_interval (b : ZMod R) (hx : 0 ≤ X) (x : ℤ) :
    x ∈ box (length X b) ↔ start X b+x ∈ slice (box X) b := by
  let u := ⌊(X-representative b)/R⌋
  let l := start X b
  have hle : l ≤ u := Int.floor_mono (div_le_div_of_nonneg_right
    (sub_le_sub_right hx _) (by positivity))
  have he : (length X b:ℤ) = u-l := by
    rw [length,slice_interval,Sieve.scaledI,Sieve.spanI,Int.card_Ioc]
    exact Int.toNat_of_nonneg (sub_nonneg.mpr hle)
  rw [slice_interval,box,mem_Icc,Int.floor_natCast,Sieve.scaledI,Sieve.spanI,mem_Ioc,he]
  change (1 ≤ x ∧ x ≤ u-l) ↔ l < l+x ∧ l+x ≤ u
  omega

theorem modulated_hat (b : ZMod R) (hA : A ⊆ box X) (hx : 0 ≤ X) (ξ θ : ℝ) :
    ‖indicatorHat (slice A b) (R*ξ+θ)‖ =
      ‖fourierSum (box (length X b)) (signal A X ξ b) θ‖ := by
  let U := (box (length X b)).filter (fun x => start X b + x ∈ slice A b)
  have he : slice A b = U.image (fun x => start X b + x) := by
    ext y
    constructor
    · intro hy
      have hm : start X b + (y-start X b) ∈ slice A b := by rwa [add_sub_cancel]
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨(translate_interval b hx _).mpr
        (mem_slice.mpr (hA (mem_slice.mp hm))),hm⟩,add_sub_cancel _ _⟩
    · rintro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
  have hp : indicatorHat (slice A b) (R*ξ+θ) =
      e (-(start X b:ℝ)*(R*ξ+θ)) *
        fourierSum (box (length X b)) (signal A X ξ b) θ := by
    rw [he,indicatorHat,fourierSum,fourierSum,sum_image (by intro x _ y _; exact add_left_cancel)]
    simp only [signal,ite_mul,zero_mul,← sum_filter,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [one_mul,← e_add,← e_add]
    congr 1; push_cast; ring
  rw [hp,norm_mul,e_norm,one_mul]

theorem total_length (X : ℝ) (R : ℕ) [NeZero R] :
    ∑ b : ZMod R, length X b = (box X).card := by
  have he (b : ZMod R) : length X b = (fiber (box X) b).card := by
    rw [fiber_eq_lift,card_image_of_injective _ (lift_injective b)]
    rfl
  simpa only [sum_const,smul_eq_mul,mul_one,← he] using fiber_sum (box X) R (fun _ => (1:ℕ))

theorem total_length_sq (R : ℕ) [NeZero R] (hx : 0 < X) (hr : (R:ℝ) ≤ X) :
    (R:ℝ) * ∑ b : ZMod R, (length X b:ℝ)^2 ≤ 2*X^2 := by
  have hr0 : 0 < (R:ℝ) := by exact_mod_cast NeZero.pos R
  have hl (b : ZMod R) : (length X b:ℝ) ≤ 2*(X/R) := by
    have h : (length X b:ℝ) - X/R ≤ 1 := (abs_le.mp (slice_length b hx.le)).2
    linarith [(one_le_div hr0).mpr hr]
  have hh : (∑ b : ZMod R, (length X b:ℝ)) ≤ X := by
    rw [← Nat.cast_sum,total_length]
    exact box_card_le hx.le
  calc
    _ ≤ (R:ℝ) * ∑ b : ZMod R, (length X b:ℝ) * (2*(X/R)) := by
      apply mul_le_mul_of_nonneg_left _ hr0.le
      exact sum_le_sum fun b _ => by rw [sq]; gcongr; exact hl b
    _ ≤ R*(X*(2*(X/R))) := by rw [← sum_mul]; gcongr
    _ = _ := by field_simp

end GroupIntersective.Sparse
