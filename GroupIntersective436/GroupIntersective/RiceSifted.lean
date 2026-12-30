import GroupIntersective.RiceStationary

/-! # The local sieve condition

At a sifted prime p the weight depends only on the class modulo p^γ.
For n ≥ 2γ translate by p^(n-γ). The remaining linear character
vanishes on each retained class. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace GroupIntersective.Rice
variable {p n : ℕ} {a : ℤ} {f : ℤ[X]} {U : ℝ}

theorem guard_iff (hp : p.Prime) (x : ℤ) :
    Wq f U (p^n) x ↔
      ((p:ℝ) ≤ U → p^gamma f p ∣ p^n → ¬ ((p^gamma f p:ℕ):ℤ) ∣ (derivative f).eval x) := by
  constructor
  · exact fun h hu => h p (mem_smallPrimes.mpr ⟨hp,hu⟩)
  · intro h r hr hd
    obtain ⟨hr',hu⟩ := mem_smallPrimes.mp hr
    have h1 : r ∣ r^gamma f r := dvd_pow_self _ (gamma_pos _ _).ne'
    have he := (Nat.dvd_prime hp).mp (hr'.dvd_of_dvd_pow (h1.trans hd))
    have : r = p := he.resolve_left hr'.ne_one
    subst r
    exact h hu hd

theorem unrestricted (hp : p.Prime) [NeZero p] (hu : U < p) (f : ℤ[X]) (n : ℕ) (a : ℤ) :
    completeSum f U a (p^n) = full f (p^n) a := by
  rw [completeSum_eq]
  apply sum_congr rfl
  intro x _
  have h : Wq f U (p^n) x.val := (guard_iff hp _).mpr (fun h => False.elim (hu.not_ge h))
  rw [residueTerm,if_pos h]
  rfl

theorem sifted_zero (hp : p.Prime) (hu : (p:ℝ) ≤ U) (he : 2*gamma f p ≤ n)
    (ha : IsCoprime a ((p^n:ℕ):ℤ)) : completeSum f U a (p^n) = 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let m := p^gamma f p
  let D := p^(n-gamma f p)
  have hq : p^n = D*m := by
    unfold D m
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have hm : m ∣ D := pow_dvd_pow _ (by omega)
  let F := fun x : ℤ => if Wq f U (p^n) x then phase f (p^n) a x else 0
  have hF : period (p^n) F := by
    intro x y hx
    unfold F
    rw [Wq_congr hx,phase_period f (p^n) a hx]
  rw [completeSum_eq]
  change total (p^n) F = 0
  apply total_blocks_zero (m:=m) hF D
  intro x
  have ht (i : ℕ) : Wq f U (p^n) (x+D*(i:ℤ)) ↔ Wq f U (p^n) x := by
    have h : x ≡ x+D*(i:ℤ) [ZMOD (m:ℤ)] := by
      rw [Int.modEq_iff_dvd,add_sub_cancel_left]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hm) _
    rw [guard_iff hp,guard_iff hp]
    simp only [show ((p^gamma f p:ℕ):ℤ) = (m:ℤ) from rfl,
      dvd_eval_congr (derivative f) (dvd_refl m) h]
  simp only [F,ht]
  by_cases hx : Wq f U (p^n) x
  · simp only [if_pos hx]
    have hn := (guard_iff hp _).mp hx hu
      (show m ∣ p^n by rw [hq]; exact dvd_mul_left _ _)
    apply linear_blocks_zero ha hq x D _ hn
    intro i
    rw [mul_assoc]
    apply linearize
    rw [hq,Nat.cast_mul,mul_pow,sq (D:ℤ)]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ (Int.natCast_dvd_natCast.mpr hm)) _
  · simp [hx]

end GroupIntersective.Rice
