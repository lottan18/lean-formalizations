import OddPowers.ModernProfile

/-! The binomial expansion of the translated monomial. The top
moment in the profile has coefficient −(d+1)hα. -/

noncomputable section
open Finset Real CircleMethod
namespace OddPowers.Modern
open VMVT
variable {P q d k s : ℕ} {a : ℤ} {α : ℝ}

def coeff (d j h : ℕ) : ℝ :=
  (-(h:ℝ))^(d+1-j) * (Nat.choose (d+1) j : ℝ)

def lower (d : ℕ) (α : ℝ) (v : Fin d → ℕ) (h : ℕ) : ℝ :=
  α * ∑ j : Fin d, (v j:ℝ) * coeff d j h

def phase (d : ℕ) (α : ℝ) (u : Profile d) (h : ℕ) : ℝ :=
  lower d α u.1 h + u.2 * (-(d+1:ℝ) * h * α)

theorem expansion (x : Fin s → ℕ) (d h : ℕ) (α : ℝ) :
    α * (∑ i, ((x i:ℝ)-h)^(d+1)) =
      α * moment x (d+1) + phase d α (profile d x) h := by
  let c (j : ℕ) := (moment x j:ℝ) * coeff d j h
  have he : (∑ i, ((x i:ℝ)-h)^(d+1)) = ∑ j ∈ range (d+2), c j := by
    simp_rw [sub_eq_add_neg,add_pow]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    unfold c moment coeff
    rw [Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Nat.cast_pow,mul_assoc]
  have h1 : coeff d (d+1) h = 1 := by simp [coeff]
  have h2 : coeff d d h = -(h:ℝ)*(d+1:ℝ) := by simp [coeff,Nat.choose_succ_self_right]
  rw [he,sum_range_succ,sum_range_succ,← Fin.sum_univ_eq_sum_range]
  unfold c
  rw [h1,h2]
  simp only [phase,profile,lower]
  ring

theorem twisted_norm (x : Fin s → ℕ) (P r d : ℕ) (α : ℝ) :
    ‖twist P r (shifted (d+1) α x)‖ =
    ‖twist P r (fun h => stdExp (phase d α (profile d x) h))‖ := by
  have he : twist P r (shifted (d+1) α x) =
      stdExp (α * moment x (d+1)) * twist P r (fun h =>
        stdExp (phase d α (profile d x) h)) := by
    rw [twist,twist,mul_sum]
    apply sum_congr rfl
    intro h _
    rw [shifted,expansion,stdExp_add]
    ring
  rw [he,norm_mul,norm_stdExp,one_mul]

def shiftSum (P r d : ℕ) (α : ℝ) (u : Profile d) :=
  twist P r (fun h => stdExp (phase d α u h))

theorem group_bound (hs : 1 ≤ s) (P r d : ℕ) (α : ℝ) :
    (∑ x ∈ tuples s (2*P), ‖twist P r (shifted (d+1) α x)‖)^2 ≤
      VMVT.count d s (2*P) * (∑ u ∈ profiles s P d, ‖shiftSum P r d α u‖^2) := by
  have he : (∑ x ∈ tuples s (2*P), ‖twist P r (shifted (d+1) α x)‖) =
      ∑ u ∈ profiles s P d, ((freq d s P u).card:ℝ) * ‖shiftSum P r d α u‖ := by
    rw [← sum_fiberwise_of_maps_to (fun _ hx => profile_mem hs d (P:=P) hx)]
    apply sum_congr rfl
    intro u _
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro x hx
    rw [twisted_norm,(mem_filter.mp hx).2]
    rfl
  rw [he,← counts hs]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem reduce (hs : 1 ≤ s) (hP : 1 ≤ P) (d : ℕ) (α : ℝ) :
    ∃ r ∈ Icc 1 P, (P * ‖∑ n ∈ Icc 1 P, term (d+1) α n‖^s)^2 ≤
      (24 * (1+log P))^2 * (VMVT.count d s (2*P) *
      (∑ u ∈ profiles s P d, ‖shiftSum P r d α u‖^2)) := by
  choose l u hl hu he using (window_interval P (s:=s))
  obtain ⟨r,hr,h⟩ := completion (tuples s (2*P)) hP l u
    (fun _ _ => hl _) (fun _ _ => hu _) (shifted (d+1) α)
  have h₁ := average s (d+1) P α
  simp_rw [he] at h₁
  refine ⟨r,hr,(pow_le_pow_left₀ (by positivity) (h₁.trans h) 2).trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (group_bound hs P r d α) (sq_nonneg _)

end OddPowers.Modern
end
