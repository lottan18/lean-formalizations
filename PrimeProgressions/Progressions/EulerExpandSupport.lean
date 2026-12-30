import Progressions.EulerExpandIndex

/-! Extending the sum over tuples to all divisor allocations on P.
The Möbius factor suppresses repeated primes, and the support of χ
suppresses the extra allocations whose divisors exceed R. -/
open Finset Real
noncomputable section
namespace Progressions.Selberg
variable {α : Type} [Fintype α] [DecidableEq α] {P : Finset ℕ}
  {χ : ℝ → ℝ} {R : ℝ} {D : α → ℕ × ℕ}

lemma value_allocate (hp : ∀ p ∈ P, Nat.Prime p)
    (hc : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ R → p ∈ P)
    {g : α → ℕ} (i : α) (hd : Squarefree (g i)) (hb : g i ≤ ⌊R⌋₊) (hr : 1 < R) :
    value (fun p : ↥P => univ.filter (fun j => p.val ∣ g j)) i = g i := by
  unfold value
  have he : selected (fun p : ↥P => univ.filter (fun j => p.val ∣ g j)) i =
      (g i).primeFactors := by
    ext p
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact Nat.mem_primeFactors.mpr ⟨hp _ q.property,
        (mem_filter.mp (mem_filter.mp hq).2).2,hd.ne_zero⟩
    · intro h
      obtain ⟨h₁,h₂,h₃⟩ := Nat.mem_primeFactors.mp h
      have hle := (Nat.le_floor_iff (zero_lt_one.trans hr).le).mp
        ((Nat.le_of_dvd (Nat.pos_of_ne_zero h₃) h₂).trans hb)
      exact mem_image.mpr ⟨⟨p,hc p h₁ hle⟩,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
        ⟨mem_univ _,h₂⟩⟩,rfl⟩
  rw [he,Nat.prod_primeFactors_of_squarefree hd]

lemma divisors_allocate (hp : ∀ p ∈ P, Nat.Prime p)
    (hc : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ R → p ∈ P) (hr : 1 < R)
    (hd : SquarefreeTuple D) (ht : D ∈ tuples α R) : divisors (allocate P D) = D := by
  funext i
  simp only [tuples,Fintype.mem_piFinset] at ht
  have hh := mem_product.mp (ht i)
  exact Prod.ext
    (value_allocate hp hc (g:=fun j => (D j).1) i (hd i).1 (mem_Icc.mp hh.1).2 hr)
    (value_allocate hp hc (g:=fun j => (D j).2) i (hd i).2 (mem_Icc.mp hh.2).2 hr)

omit [Fintype α] [DecidableEq α] in
lemma coeff_support_le (hχ : Cutoff χ) (hr : 1 < R) {d : ℕ} (hd : coeff χ R d ≠ 0) :
    d ≤ ⌊R⌋₊ := by
  rw [Nat.le_floor_iff (zero_lt_one.trans hr).le]
  by_contra! h
  exact hd (by rw [coeff,hχ.support _ ((lt_div_iff₀ (log_pos hr)).mpr
    (by rw [one_mul];exact log_lt_log (zero_lt_one.trans hr) h)),mul_zero])

lemma sum_allocations (hχ : Cutoff χ) (hr : 1 < R) (hp : ∀ p ∈ P, Nat.Prime p)
    (hc : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ R → p ∈ P) (W b : ℕ) (h : α → ℤ) :
    (∑ f : Allocation P α, multiplier χ R (divisors f) * density W b h (divisors f)) =
      ∑ D ∈ tuples α R, multiplier χ R D * density W b h D := by
  refine sum_bij_ne_zero (fun f _ _ => divisors f) ?_ ?_ ?_ (fun _ _ _ => rfl)
  · intro f _ hf
    have hd := left_ne_zero_of_mul hf
    simp only [tuples,Fintype.mem_piFinset]
    intro i
    have hi := prod_ne_zero_iff.mp hd i (mem_univ _)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨value_pos hp _ i,coeff_support_le hχ hr (left_ne_zero_of_mul hi)⟩,
      mem_Icc.mpr ⟨value_pos hp _ i,coeff_support_le hχ hr (right_ne_zero_of_mul hi)⟩⟩
  · exact fun _ _ _ _ _ _ h => divisors_injective hp h
  · intro D ht hd
    have he := divisors_allocate hp hc hr (squarefree_of_multiplier (left_ne_zero_of_mul hd)) ht
    exact ⟨allocate P D,mem_univ _,by rwa [he],he⟩

end Progressions.Selberg
