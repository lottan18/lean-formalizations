import GroupIntersective.Step
import GroupIntersective.Coefficient

/-! Section 5. Geometry of the progression and the disjoint-translate
argument which excludes the large-density stopping condition. -/
noncomputable section
open Real Polynomial Finset Filter
namespace GroupIntersective

theorem box_card_le {X : ℝ} (hx : 0 ≤ X) : ((box X).card:ℝ) ≤ X := by
  have h : (0:ℤ) ≤ ⌊X⌋ := Int.floor_nonneg.mpr hx
  rw [box,Int.card_Icc,add_sub_cancel_right]
  exact (show ((⌊X⌋.toNat:ℕ):ℝ) = (⌊X⌋:ℝ) by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg h]).le.trans (Int.floor_le _)

theorem density_le_one {X : ℝ} (hx : 0 < X) {A : Finset ℤ} (hA : A ⊆ box X) :
    density A X ≤ 1 := by
  rw [density,div_le_iff₀ hx,one_mul]
  exact (Nat.cast_le.mpr (card_le_card hA)).trans (box_card_le hx.le)

theorem progression_span {X : ℝ} {x : ℤ} {s n : ℕ} (hn : 0 < n)
    (hp : Progression X x s n) :
    (s:ℝ)*(n-1:ℝ) + 1 ≤ X := by
  have h1 := (mem_Icc.mp (hp 1 (mem_Icc.mpr (by omega)))).1
  have h2 := (mem_Icc.mp (hp n (mem_Icc.mpr (by omega)))).2
  have hi : (s:ℤ)*((n:ℤ)-1) + 1 ≤ ⌊X⌋ := by linarith
  exact_mod_cast (Int.le_floor.mp hi)

theorem progression_le {X : ℝ} {x : ℤ} {s n : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hp : Progression X x s n) : (n:ℝ) ≤ X := by
  have h1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have h2 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith [progression_span hn hp]

theorem disjoint_translate {X : ℝ} {f : ℤ[X]} {A : Finset ℤ} (hx : 0 < X)
    (hA : A ⊆ box X) (hfree : Avoids f ↑A) (hd : 0 < f.eval 1) :
    2 * (A.card:ℝ) ≤ X + (↑(f.eval 1):ℝ) := by
  let d := f.eval 1
  let B := A.image (fun a => a+d)
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b,hb₂,rfl⟩ := mem_image.mp hb
    have he := hfree _ ha b hb₂ 1 one_pos (by simp [d])
    change 0 < d at hd
    omega
  have hsub : A ∪ B ⊆ box (X + d) := by
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hA ha)
      exact mem_Icc.mpr ⟨h₁,Int.le_floor.mpr ((Int.le_floor.mp h₂).trans
        (le_add_of_nonneg_right (by exact_mod_cast hd.le)))⟩
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hA hb)
      exact mem_Icc.mpr ⟨h₁.trans (le_add_of_nonneg_right hd.le),
        Int.le_floor.mpr (by rw [Int.cast_add]; exact add_le_add (Int.le_floor.mp h₂) le_rfl)⟩
  have hc : B.card = A.card := card_image_of_injective _ (fun _ _ he => add_right_cancel he)
  have hl : 0 < d := hd
  have ht := (Nat.cast_le.mpr (card_le_card hsub)).trans (box_card_le (by positivity))
  rw [card_union_of_disjoint hdis,hc,Nat.cast_add,← two_mul] at ht
  exact ht

/-- The right side of the modulus bound grows slowly enough that
every fixed power of it is o(X). Here the required factor is 1/3. -/
theorem eventual_scale_small {ε : ℝ} (he : 0 < ε) (R : ℝ) (hR : 0 < R) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ ℓ : ℕ, (ℓ:ℝ) ≤ exp ((log X)^modulusExponent ε) →
      R * (ℓ:ℝ)^k ≤ X/3 := by
  let b := modulusExponent ε
  have hb : 0 < 1-b := by
    dsimp [b]
    rw [modulusExponent_eq he]
    linarith [(exponent_bounds he).2]
  have ht := (tendsto_rpow_atTop hb).comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop
      (2*log (3*R)), ht.eventually_ge_atTop (2*k)] with X hX h₁ h₂
  intro ℓ hℓ
  change 2*(k:ℝ) ≤ (log X)^(1-b) at h₂
  have hx := log_pos hX
  have hm := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (log X)^b)
  rw [← Real.rpow_add hx, sub_add_cancel,Real.rpow_one] at hm
  calc
    _ ≤ R * (exp ((log X)^b))^k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hℓ _) hR.le
    _ ≤ _ := by
      rw [← exp_nat_mul,le_div_iff₀' (by norm_num : (0:ℝ) < 3),← mul_assoc,
        ← exp_log (by positivity : 0 < 3*R), ← exp_add, ← le_log_iff_exp_le (by linarith)]
      linarith

variable {h : ℤ[X]} (hi : IsIntersective h)

theorem eventual_density_cap (hk : 2 ≤ h.natDegree) (hpos : ∀ n : ℤ, 0 < n → 0 < h.eval n)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ), 0 < ℓ →
      (ℓ:ℝ) ≤ exp ((log X)^modulusExponent ε) →
      ∀ A : Finset ℤ, A ⊆ box X → Avoids (auxiliary hi ℓ) ↑A → density A X ≤ 2/3 := by
  let R : ℝ := (h.natDegree+1:ℝ) * coefficientConstant h
  have hR : 0 ≤ R := mul_nonneg (by positivity)
    (by exact_mod_cast coefficientConstant_nonneg h)
  filter_upwards [eventually_gt_atTop 0,eventual_scale_small he (R+1) (by positivity)
    (h.natDegree-1)] with X hx hbound
  intro ℓ hℓ hl A hA hfree
  have hhigh : (auxiliary hi ℓ).eval 1 ≤ |(auxiliary hi ℓ).eval 1| := le_abs_self _
  have hd' : (↑((auxiliary hi ℓ).eval 1):ℝ) ≤ R * (ℓ:ℝ)^(h.natDegree-1) := by
    dsimp [R]
    exact_mod_cast hhigh.trans (auxiliary_one_bound hi (by omega) hℓ)
  have hd : 0 < (auxiliary hi ℓ).eval 1 := by
    have h := hpos _ (show 0 < residue hi ℓ + (ℓ:ℤ)*1 by
      linarith [(residue_bounds hi hℓ).1])
    rw [auxiliary_eval hi hℓ 1] at h
    exact pos_of_mul_pos_right h (by positivity)
  have hsmall := hd'.trans ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity)).trans (hbound ℓ hl))
  rw [density,div_le_iff₀ hx]
  linarith [disjoint_translate hx hA hfree hd]

end GroupIntersective
