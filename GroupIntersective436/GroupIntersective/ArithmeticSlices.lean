import GroupIntersective.SparseParts

/-! Equation (12.6), and translation of each residue interval to [N_b]
for the application of the arithmetic level inequality. -/
noncomputable section
open Real Finset ComplexConjugate
namespace GroupIntersective.Sparse

def representative {R : ℕ} (b : ZMod R) : ℤ := b.val

def lift {R : ℕ} (b : ZMod R) (m : ℤ) := representative b + (R:ℤ)*m

def slice (A : Finset ℤ) {R : ℕ} (b : ZMod R) :=
  (fiber A b).image fun n => (n-representative b)/(R:ℤ)

variable {R : ℕ} [NeZero R]

theorem cast_rep (b : ZMod R) : (representative b : ZMod R) = b := by simp [representative]

theorem lift_injective (b : ZMod R) : Function.Injective (lift b) := by
  intro m n h
  exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne R : (R:ℤ) ≠ 0) (add_left_cancel h)

theorem lift_div {n : ℤ} {b : ZMod R} (h : (n:ZMod R) = b) :
    lift b ((n-representative b)/(R:ℤ)) = n := by
  have hd : (R:ℤ) ∣ n-representative b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,cast_rep,h,sub_self]
  rw [lift,Int.mul_ediv_cancel' hd,add_sub_cancel]

theorem mem_slice {A : Finset ℤ} {b : ZMod R} {m : ℤ} : m ∈ slice A b ↔ lift b m ∈ A := by
  constructor
  · intro hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hn,hb⟩ := mem_filter.mp hn
    rwa [lift_div hb]
  · intro h
    have he : (lift b m:ZMod R) = b := by simp [lift,cast_rep]
    exact mem_image.mpr ⟨lift b m,mem_filter.mpr ⟨h,he⟩,lift_injective b (lift_div he)⟩

theorem fiber_eq_lift (A : Finset ℤ) (b : ZMod R) : fiber A b = (slice A b).image (lift b) := by
  ext n
  rw [fiber,mem_filter,mem_image]
  constructor
  · rintro ⟨hn,hb⟩
    exact ⟨_,mem_slice.mpr (by rw [lift_div hb]; exact hn),lift_div hb⟩
  · rintro ⟨m,hm,rfl⟩
    exact ⟨mem_slice.mp hm,by simp [lift,cast_rep]⟩

theorem slice_hat (A : Finset ℤ) (b : ZMod R) (θ : ℝ) :
    indicatorHat (fiber A b) θ = e (-(representative b:ℝ)*θ) * indicatorHat (slice A b) (R*θ) := by
  rw [fiber_eq_lift,indicatorHat,indicatorHat,fourierSum,fourierSum,
    sum_image (lift_injective b).injOn,mul_sum]
  apply sum_congr rfl
  intro n _
  rw [one_mul,one_mul,← e_add,lift]
  congr 1
  push_cast
  ring

theorem equation_12_6 (A : Finset ℤ) (R : ℕ) [NeZero R] (θ : ℝ) :
    ∑ a ∈ range R, ‖indicatorHat A (a/(R:ℝ)+θ)‖^2 =
      R * ∑ b : ZMod R, ‖indicatorHat (slice A b) (R*θ)‖^2 := by
  simp only [← (show ∀ b : ZMod R, ‖indicatorHat (fiber A b) θ‖ =
      ‖indicatorHat (slice A b) (R*θ)‖ from fun b => by rw [slice_hat,norm_mul,e_norm,one_mul])]
  exact fourier_fiber_energy A (fun _ => 1) R θ

theorem slice_length (b : ZMod R) {X : ℝ} (hx : 0 ≤ X) :
    |((slice (box X) b).card:ℝ) - X/R| ≤ 1 := by
  have he := Sieve.residue_count (NeZero.pos R) b hx
  rw [← box_spanI,sub_zero] at he
  have ht := congrArg Finset.card (fiber_eq_lift (box X) b)
  rw [card_image_of_injective _ (lift_injective b)] at ht
  rw [← ht]; exact he

end GroupIntersective.Sparse
