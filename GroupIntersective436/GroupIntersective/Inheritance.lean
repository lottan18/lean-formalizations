import GroupIntersective.Auxiliary

/-! Proposition 4.1. Passing to a subprogression with common difference λ(q)
replaces h_ℓ by h_{qℓ}. -/
noncomputable section
open Polynomial Finset
namespace GroupIntersective

/-- Avoidance permits the zero difference. -/
def Avoids (f : ℤ[X]) (A : Set ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ n : ℕ, 0 < n → x - y = f.eval (n:ℤ) → x = y

variable {h : ℤ[X]} (hi : IsIntersective h)

theorem inheritance_value {ℓ q : ℕ} (hℓ : 0 < ℓ) (hq : 0 < q) {n : ℕ} (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ (auxiliary hi ℓ).eval (m:ℤ) =
      (scale hi q : ℤ) * (auxiliary hi (q*ℓ)).eval (n:ℤ) := by
  have hqℓ := mul_pos hq hℓ
  obtain ⟨r,hr⟩ := residue_coherent hi hqℓ (dvd_mul_left ℓ q)
  have hu : 0 < residue hi (q*ℓ) + ((q*ℓ:ℕ):ℤ)*n := by
    have hb := (residue_bounds hi hqℓ).1
    have hne : (1:ℤ) ≤ n := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_left hne (show 0 ≤ ((q*ℓ:ℕ):ℤ) by positivity)]
  have he : residue hi (q*ℓ) + ((q*ℓ:ℕ):ℤ)*n = residue hi ℓ + (ℓ:ℤ)*(r + q*n) := by
    push_cast
    linear_combination hr
  have hpos : 0 < r + (q:ℤ)*n := by
    rw [he] at hu
    exact pos_of_mul_pos_right (by linarith [(residue_bounds hi hℓ).2] :
      0 < (ℓ:ℤ)*(r + q*n)) (by positivity)
  refine ⟨(r + (q:ℤ)*n).toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hpos.le]
  apply mul_left_cancel₀ (show (scale hi ℓ:ℤ) ≠ 0 by exact_mod_cast (scale_pos hi ℓ).ne')
  rw [← auxiliary_eval hi hℓ, ← he, auxiliary_eval hi hqℓ, scale_mul hi hq hℓ, Nat.cast_mul]
  ring

/-- Rice's inheritance proposition, valid also for arbitrary integer subsets. -/
theorem proposition_4_1 {ℓ q : ℕ} (hℓ : 0 < ℓ) (hq : 0 < q) {A A' : Set ℤ} {x : ℤ}
    (ha : Avoids (auxiliary hi ℓ) A)
    (hs : ∀ y ∈ A', x + (scale hi q:ℤ)*y ∈ A) :
    Avoids (auxiliary hi (q*ℓ)) A' := by
  intro y hy z hz n hn he
  obtain ⟨m,hm,hval⟩ := inheritance_value hi hℓ hq hn
  have hu := ha _ (hs y hy) _ (hs z hz) m hm (by rw [hval, ← he]; ring)
  exact mul_left_cancel₀ (show (scale hi q:ℤ) ≠ 0 by exact_mod_cast (scale_pos hi q).ne')
    (add_left_cancel hu)

end GroupIntersective
