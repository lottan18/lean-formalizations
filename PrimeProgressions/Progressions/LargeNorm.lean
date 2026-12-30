import Progressions.DiagonalScale
open Real Filter Finset PrimeLattice.CoherentDensification PrimeLattice.IndependentBases
noncomputable section
namespace Progressions.Diagnostic
open Progressions.Dual

theorem growth {L b n : ℕ} {c ρ x m : ℝ}
    (hρ : 0 < ρ) (hx : 1 < x) (hh : 2^n / ρ < x) (hc : 0 < c) (hc' : x ≤ c^2)
    (ho : 2*(L*b+1)+1 ≤ n) (hm : 0 ≤ m) (hm' : m ≤ x^L) :
    m^b * 2^n < ρ * c^(n-1) := by
  have he := (div_lt_iff₀ hρ).mp hh
  have hx' := zero_lt_one.trans hx
  have h1 : 1 ≤ c := by nlinarith
  calc
    _ ≤ (x^L)^b * 2^n := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hm' _) (by positivity)
    _ < (x^L)^b * (x * ρ) := mul_lt_mul_of_pos_left he (by positivity)
    _ = ρ * x^(L*b+1) := by rw [pow_succ,pow_mul];ring
    _ ≤ ρ * (c^2)^(L*b+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx'.le hc' _) hρ.le
    _ ≤ _ := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hρ.le

variable {s k M d N : ℕ} [NeZero M] [NeZero N] {A : Type}

theorem large_norm {S : Finset (Box d N)} {c ρ : ℝ} {nu : Box d N → ℝ}
    (hc : 0 < c) (hn : ∀ x, 0 ≤ nu x) (h : ∀ x ∈ S, c ≤ nu x)
    (hf : ρ ≤ mass (fun x => if x ∈ S then c else 0))
    (q : A → Fin s → Box d N) (a : Fin k → A)
    (hb : (M:ℝ)^(s*k) * 2^Fintype.card (Fin k → V s) <
      ρ*c^(Fintype.card (Fin k → V s)-1)) :
    1 < cubeNorm (joint M q a) (fun x => nu x - 1) := by
  have h₁ := high_moment hc hn h hf (n:=Fintype.card (Fin k → V s)) Fintype.card_pos
  have h₂ := diagonal_box (M:=M) q a hn
  have hu : 2^Fintype.card (Fin k → V s) < cubeForm (joint M q a) (fun _ => nu) :=
    lt_of_mul_lt_mul_left (hb.trans_le (h₁.trans h₂)) (by positivity)
  have htri := cubeNorm_triangle_of_gcs (joint M q a) (joint_gcs q a)
    (fun x => nu x - 1) (fun _ => 1)
  simp only [sub_add_cancel,cubeNorm_one] at htri
  by_contra! hlo
  have ht : cubeNorm (joint M q a) nu ≤ 2 := by linarith
  have hw := pow_le_pow_left₀ (cubeNorm_nonneg _ _) ht (Fintype.card (Fin k → V s))
  rw [cubeNorm_pow_card] at hw
  exact hu.not_ge ((le_abs_self _).trans hw)

theorem large_weight_norm {L W B : ℕ} {S : Finset (Vec d)} {b : Vec d}
    {c ρ x : ℝ} {nu : Box d N → ℝ}
    (hc : 0 < c) (hn : ∀ z, 0 ≤ nu z) (h : Bounded (weight S W B b c) nu)
    (hf : ρ ≤ mass (N:=N) (weight S W B b c))
    (q : A → Fin s → Box d N) (a : Fin k → A)
    (hρ : 0 < ρ) (hx : 1 < x) (hh : 2^Fintype.card (Fin k → V s) / ρ < x)
    (hc' : x ≤ c^2) (ho : 2*(L*(s*k)+1)+1 ≤ Fintype.card (Fin k → V s))
    (hm : (M:ℝ) ≤ x^L) :
    1 < cubeNorm (joint M q a) (fun z => nu z - 1) := by
  classical
  apply large_norm (S:=points S W B b N) hc hn _ hf q a
    (growth hρ hx hh hc hc' ho (Nat.cast_nonneg M) hm)
  intro z hz
  simpa [weight,hz] using (h z).2

end Progressions.Diagnostic
