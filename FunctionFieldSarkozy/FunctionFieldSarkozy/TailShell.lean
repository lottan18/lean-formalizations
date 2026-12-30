import FunctionFieldSarkozy.Coefficients

/-! Lemma 9.2. Group the three squarefree moduli by their largest degree.
In the first orientation, bound the third modulus by divisibility, then use
the two gcd sums. The fixed fifth power here is the exponent 2+3 of §9. -/
namespace FunctionFieldSarkozy.Paper.Tail
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {m : ℕ} {r x y z : K[X]} {D : ℝ}

def Good (m : ℕ) (x : K[X]) : Prop := x.Monic ∧ Squarefree x ∧ x.natDegree ≤ m
def tau (x : K[X]) := (2:ℝ)^(factors x).card
def W (x : K[X]) := tau x ^ 5 / size x
def H (x r : K[X]) := size (GCDMonoid.gcd x r) / size x
def L (K : Type*) [Field K] [Fintype K] (m : ℕ) := ((m:ℝ)+1)*Fintype.card K

theorem tau_pos (x : K[X]) : 0 < tau x := by unfold tau; positivity
theorem W_pos (x : K[X]) : 0 < W x := div_pos (pow_pos (tau_pos _) _) (size_pos _)
theorem H_pos (x r : K[X]) : 0 < H x r := div_pos (size_pos _) (size_pos _)
theorem L_pos (K : Type*) [Field K] [Fintype K] (m : ℕ) : 0 < L K m := by unfold L; positivity

theorem tau_le (hd : Series.DivisorLimit K m D) (hx : Good m x) : tau x ≤ D :=
  hd x hx.1 hx.2.1 hx.2.2

theorem tau_mul (hx : x.Monic) (hy : y.Monic) : tau (x*y) ≤ tau x * tau y := by
  have hu : factors (x*y) ⊆ factors x ∪ factors y := by
    intro p hp
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    obtain ⟨hi,hm⟩ := (mem_primes.mp h).2
    apply mem_union.mpr
    rcases hi.prime.dvd_or_dvd hp' with h | h
    · exact Or.inl (mem_filter.mpr ⟨mem_primes.mpr
        ⟨natDegree_le_of_dvd h hx.ne_zero,hi,hm⟩,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_primes.mpr
        ⟨natDegree_le_of_dvd h hy.ne_zero,hi,hm⟩,h⟩)
  unfold tau
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) ((card_le_card hu).trans (card_union_le _ _))

theorem size_divisibility (hx : x.Monic) (hz : z.Monic) (h : x ∣ r*y*z) :
    size x ≤ size (GCDMonoid.gcd x r) * size (GCDMonoid.gcd y x) * size z := by
  have hr := ne_zero_of_dvd_ne_zero hx.ne_zero (gcd_dvd_left x r)
  have hy := ne_zero_of_dvd_ne_zero hx.ne_zero (gcd_dvd_left x y)
  have hh := (dvd_gcd_mul_of_dvd_mul h).trans (mul_dvd_mul_right (gcd_mul_dvd_mul_gcd x r y) z)
  rw [gcd_comm y x,← size_mul hr hy,← size_mul (mul_ne_zero hr hy) hz.ne_zero]
  apply pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos))
  exact natDegree_le_of_dvd hh (mul_ne_zero (mul_ne_zero hr hy) hz.ne_zero)

private theorem real_bound {X Y Z A B a b c d D : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (he : X ≤ A*B*Z) (hp : a^3*b^5*c^5*d^5 ≤ D^18) :
    a^3 * (b^5/X) * (c^5/Y) * (d^5/Z) ≤ D^18/X * (A/X) * (B/Y) := by
  have h := mul_le_mul hp he hX.le (by positivity : 0 ≤ D^18)
  field_simp
  linarith only [h]

theorem third_sum (hd : Series.DivisorLimit K m D) (hr : Good m r) (hx : Good m x)
    (hy : Good m y) (he : x.natDegree = m) (S : Finset K[X])
    (hs : ∀ z ∈ S, Good m z ∧ x ∣ r*y*z ∧ z ∣ r*x*y) :
    ∑ z ∈ S, tau r^3 * W x * W y * W z ≤
      D^21 / (Fintype.card K:ℝ)^m * H x r * H y x := by
  have hD := (tau_pos _).trans_le (tau_le hd hx)
  have hcard : (S.card:ℝ) ≤ D*D*D := by
    have hu : S ⊆ divisorPool (r*x*y) := by
      intro z hz
      obtain ⟨hg,_,h⟩ := hs z hz
      exact mem_divisorPool ((hr.1.mul hx.1).mul hy.1) hg.1 hg.2.1 h
    apply le_trans (b:=tau (r*x*y))
    · unfold tau
      exact_mod_cast (card_le_card hu).trans (divisorPool_card _)
    apply (tau_mul (hr.1.mul hx.1) hy.1).trans
    have hh := tau_mul hr.1 hx.1
    have hxr := tau_le hd hx
    have hrr := tau_le hd hr
    have hyr := tau_le hd hy
    exact mul_le_mul (hh.trans (mul_le_mul hrr hxr (tau_pos _).le hD.le)) hyr (tau_pos _).le
      (by positivity)
  have hsz : size x = (Fintype.card K:ℝ)^m := by rw [size,he]
  have hX := size_pos x
  have hY := size_pos y
  have h1 := H_pos x r
  have h2 := H_pos y x
  rw [← hsz]
  calc
    _ ≤ ∑ _z ∈ S, D^18 / size x * H x r * H y x := by
      apply sum_le_sum
      intro z hz
      obtain ⟨hg,ht,_⟩ := hs z hz
      have hZ := size_pos z
      have hprod : tau r^3 * tau x^5 * tau y^5 * tau z^5 ≤ D^18 := by
        have hr' := tau_le hd hr
        have hx' := tau_le hd hx
        have hy' := tau_le hd hy
        have hz' := tau_le hd hg
        have := tau_pos r
        have := tau_pos x
        have := tau_pos y
        have := tau_pos z
        calc
          _ ≤ D^3*D^5*D^5*D^5 := by gcongr
          _ = D^18 := by ring
      have he := size_divisibility hx.1 hg.1 ht
      exact real_bound hX hY hZ he hprod
    _ = S.card * (D^18 / size x * H x r * H y x) := by simp
    _ ≤ D*D*D * (D^18 / size x * H x r * H y x) := mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg hD.le 18) hX.le) h1.le) h2.le)
    _ = _ := by ring

end
end FunctionFieldSarkozy.Paper.Tail
