import Progressions.Residues
import Mathlib.NumberTheory.Primorial

/-! Admissibility gives a positive proportion of the expected number
of residue classes. A telescoping correction handles all primes beyond
a fixed cutoff, without an asymptotic estimate for the primes. -/
open Finset
noncomputable section
namespace Progressions.Twins
variable {H : Finset ℕ} {p W w : ℕ}

theorem allowed_mul_eq (H : Finset ℕ) (hp : 0 < p) (hw : 0 < W) (hc : p.Coprime W) :
    (allowed H (p*W)).card = (allowed H p).card * (allowed H W).card := by
  apply le_antisymm (allowed_mul H hp hw hc)
  rw [← card_product]
  apply card_le_card_of_surjOn (fun n => (n % p,n % W))
  rintro ⟨a,b⟩ hab
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨ha,ha'⟩ := allowed_mem.mp ha
  obtain ⟨hb,hb'⟩ := allowed_mem.mp hb
  let x := Nat.chineseRemainder hc a b
  refine ⟨x.val,allowed_mem.mpr ⟨Nat.chineseRemainder_lt_mul hc a b hp.ne' hw.ne',?_⟩,?_⟩
  · intro q hq hqd t ht hd
    rcases hq.dvd_mul.mp hqd with hd'|hd'
    · exact ha' q hq hd' t ht (((x.property.1.add_right t).dvd_iff hd').mp hd)
    · exact hb' q hq hd' t ht (((x.property.2.add_right t).dvd_iff hd').mp hd)
  · exact Prod.ext (Eq.trans x.property.1 (Nat.mod_eq_of_lt ha))
      (Eq.trans x.property.2 (Nat.mod_eq_of_lt hb))

private def opposite (p n : ℕ) := (p - n % p) % p

private lemma opposite_dvd (hp : p.Prime) (n : ℕ) : p ∣ opposite p n + n := by
  have he : opposite p n ≡ p - n%p [MOD p] := Nat.mod_mod _ _
  have hn : n ≡ n%p [MOD p] := (Nat.mod_mod _ _).symm
  rw [(he.add hn).dvd_iff (dvd_refl _),Nat.sub_add_cancel (Nat.mod_lt n hp.pos).le]

theorem allowed_prime_pos (hH : Admissible H) (hp : p.Prime) :
    0 < (allowed H p).card := by
  obtain ⟨a,ha⟩ := hH p hp
  refine card_pos.mpr ⟨opposite p a,allowed_mem.mpr ⟨Nat.mod_lt _ hp.pos,?_⟩⟩
  intro q hq hd t ht h
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
  exact ha t ht (Nat.ModEq.add_left_cancel' _ ((Nat.modEq_zero_iff_dvd.mpr
    (opposite_dvd hq a)).trans (Nat.modEq_zero_iff_dvd.mpr h).symm))

theorem allowed_prime_lower (H : Finset ℕ) (hp : p.Prime) :
    p ≤ (allowed H p).card + H.card := by
  classical
  have ht : range p ⊆ allowed H p ∪ H.image (opposite p) := by
    intro b hb
    have hb' := mem_range.mp hb
    by_cases hh : ∃ a ∈ H, p ∣ b+a
    · obtain ⟨a,ha,hd⟩ := hh
      refine mem_union_right _ (mem_image.mpr ⟨a,ha,?_⟩)
      exact (Nat.ModEq.add_right_cancel' a ((Nat.modEq_zero_iff_dvd.mpr
        (opposite_dvd hp a)).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm)).eq_of_lt_of_lt
          (Nat.mod_lt _ hp.pos) hb'
    refine mem_union_left _ (allowed_mem.mpr ⟨hb',?_⟩)
    intro q hq hd a ha h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    exact hh ⟨a,ha,h⟩
  have he := card_le_card ht
  rw [card_range] at he
  exact he.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))


private lemma primorial_step (w : ℕ) :
    primorial (w+1) = if Nat.Prime (w+1) then (w+1)*primorial w else primorial w := by
  unfold primorial
  rw [range_add_one,filter_insert]
  split
  · rw [prod_insert (by simp)]
  rfl

private lemma step_coprime (hp : Nat.Prime (w+1)) : (w+1).Coprime (primorial w) :=
  hp.coprime_iff_not_dvd.mpr fun hd => (Nat.not_succ_le_self w) (hp.dvd_primorial_iff.mp hd)

theorem allowed_pos (hH : Admissible H) (w : ℕ) :
    0 < (allowed H (primorial w)).card := by
  induction w with
  | zero =>
    rw [primorial_zero]
    exact card_pos.mpr ⟨0,allowed_mem.mpr ⟨zero_lt_one,fun _ hp hd => (hp.not_dvd_one hd).elim⟩⟩
  | succ w ih =>
    rw [primorial_step]
    split
    · next hp =>
      rw [allowed_mul_eq _ hp.pos (primorial_pos _) (step_coprime hp)]
      exact Nat.mul_pos (allowed_prime_pos hH hp) ih
    exact ih

private lemma local_upper {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (k : ℕ) :
    (1-t)^k ≤ 1 - k*t + (k:ℝ)^2 * t^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    apply (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ht')).trans
    nlinarith [show 0 ≤ (k:ℝ)^2*t^3 by positivity, show 0 ≤ (k:ℝ)*t^2 by positivity]


/-- The excess of (1-1/p)^k over 1-k/p costs at most k²/p².
Reserve twice this amount at every step using consecutive integers,
whether or not the next integer is prime. -/
private def reserve (k : ℕ) (w : ℕ) : ℝ :=
  1/2 + 2 * (k:ℝ)^2 / w

private def cutoff (k : ℕ) := 4*(k+1)^2

private lemma cutoff_bounds {k : ℕ} (hw : cutoff k ≤ w) :
    0 < (w:ℝ) ∧ 2 * (k:ℝ) ≤ w ∧ 4 * (k:ℝ)^2 ≤ w := by
  have ht : 4*((k:ℝ)+1)^2 ≤ w := by exact_mod_cast hw
  constructor
  · exact lt_of_lt_of_le (by positivity) ht
  constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) k]

private lemma reserve_le {k : ℕ} (hw : cutoff k ≤ w) : reserve k w ≤ 1 := by
  obtain ⟨hw',_,ht⟩ := cutoff_bounds hw
  unfold reserve
  rw [← le_sub_iff_add_le',div_le_iff₀ hw']
  linarith

private lemma reserve_drop {k : ℕ} (hw : cutoff k ≤ w) :
    2 * (k:ℝ)^2 * (1/((w:ℝ)+1))^2 ≤ reserve k w - reserve k (w+1) := by
  have hw' := (cutoff_bounds hw).1
  rw [reserve,reserve,Nat.cast_add,Nat.cast_one,add_sub_add_left_eq_sub]
  field_simp
  nlinarith [sq_nonneg (k:ℝ)]


private lemma reserve_local {k : ℕ} (hw : cutoff k ≤ w) :
    reserve k (w+1) * (1 - 1/((w:ℝ)+1))^k ≤
      reserve k w * (1 - (k:ℝ) * (1/((w:ℝ)+1))) := by
  let t := 1/((w:ℝ)+1)
  obtain ⟨hw',hk,_⟩ := cutoff_bounds hw
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have he : (k:ℝ) * t ≤ 1/2 := by
    unfold t
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have ha : 1/2 ≤ (1-t)^k := by
    rw [sub_eq_add_neg]
    exact le_trans (by linarith : 1/2 ≤ 1 + (k:ℝ) * -t)
      (one_add_mul_le_pow (by linarith) k)
  have hd : (k:ℝ)^2 * t^2 ≤ (reserve k w - reserve k (w+1)) * (1-t)^k := by
    apply le_trans _ (mul_le_mul (reserve_drop hw) ha (by norm_num)
      ((by positivity : 0 ≤ 2*(k:ℝ)^2*t^2).trans (reserve_drop hw)))
    unfold t
    exact le_of_eq (by ring)
  have hu := mul_le_mul_of_nonneg_left (local_upper ht ht' k)
    (by unfold reserve; positivity : 0 ≤ reserve k w)
  have hb := mul_le_of_le_one_left
    (by positivity : 0 ≤ (k:ℝ)^2 * t^2) (reserve_le hw)
  change reserve k (w+1) * (1-t)^k ≤ reserve k w * (1 - (k:ℝ)*t)
  nlinarith only [hu,hd,hb]


private def expected (k W : ℕ) : ℝ := W * ((W.totient:ℝ)/W)^k

private lemma expected_nonneg (k W : ℕ) : 0 ≤ expected k W := by
  unfold expected; positivity

private lemma expected_mul (k : ℕ) (hc : p.Coprime W) :
    expected k (p*W) = expected k p * expected k W := by
  simp only [expected,Nat.totient_mul hc,Nat.cast_mul,mul_div_mul_comm,mul_pow]
  ring

private lemma reserve_prime (hw : cutoff H.card ≤ w) (hp : Nat.Prime (w+1)) :
    reserve H.card (w+1) * expected H.card (w+1) ≤
      reserve H.card w * (allowed H (w+1)).card := by
  have hp' : 0 < (w:ℝ)+1 := by positivity
  have hcard : (w:ℝ)+1 ≤ (allowed H (w+1)).card + (H.card:ℝ) :=
    by exact_mod_cast allowed_prime_lower H hp
  rw [expected,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,
    Nat.cast_add,Nat.cast_one,sub_div,div_self hp'.ne',mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (reserve_local hw) hp'.le).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by unfold reserve; positivity)
  rw [mul_sub,mul_one,mul_left_comm,mul_div_cancel₀ _ hp'.ne']
  linarith

private lemma early (hH : Admissible H) (hw : w ≤ cutoff H.card) :
    (primorial (cutoff H.card) : ℝ)⁻¹ * expected H.card (primorial w) ≤
      (allowed H (primorial w)).card := by
  have hu : ((primorial w).totient:ℝ)/primorial w ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (primorial_pos w))]
    exact Nat.cast_le.mpr (Nat.totient_le _)
  apply le_trans _ (Nat.one_le_cast.mpr (allowed_pos hH w))
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr (primorial_pos _)),mul_one,expected]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) hu)).trans (Nat.cast_le.mpr (primorial_mono hw))


private lemma late (hH : Admissible H) (hw : cutoff H.card ≤ w) :
    (primorial (cutoff H.card) : ℝ)⁻¹ * reserve H.card w * expected H.card (primorial w) ≤
      (allowed H (primorial w)).card := by
  induction w, hw using Nat.le_induction with
  | base =>
    apply le_trans _ (early hH le_rfl)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (reserve_le le_rfl)) (expected_nonneg _ _)
  | succ w hw ih =>
    rw [primorial_step]
    split
    · next hp =>
      have hc := step_coprime hp
      rw [expected_mul _ hc,allowed_mul_eq _ hp.pos (primorial_pos _) hc,Nat.cast_mul]
      rw [← mul_assoc,mul_assoc _ (reserve _ _)]
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (reserve_prime hw hp) (by positivity : 0 ≤ (primorial (cutoff H.card):ℝ)⁻¹))
        (expected_nonneg _ _))
      apply le_trans _ (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (allowed H (w+1)).card))
      exact le_of_eq (by ring)
    · have hr : reserve H.card (w+1) ≤ reserve H.card w :=
        sub_nonneg.mp ((by positivity : 0 ≤ 2*(H.card:ℝ)^2*(1/((w:ℝ)+1))^2).trans
          (reserve_drop hw))
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr (by positivity)) (expected_nonneg _ _)) ih

/-- Lower bound complementary to Progressions.residue_count. The
constant is independent of the primorial cutoff w. -/
theorem residue_count_lower (hH : Admissible H) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℕ, let W := primorial w
      c * W * ((W.totient:ℝ)/W)^H.card ≤ ((allowed H W).card:ℝ) := by
  have hp := primorial_pos (cutoff H.card)
  let a := (primorial (cutoff H.card):ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a * (1/2),by positivity,?_⟩
  intro w
  change a * (1/2) * (primorial w:ℝ) * _ ≤ _
  rw [mul_assoc (a * (1/2))]
  rcases le_total w (cutoff H.card) with hw|hw
  · apply le_trans _ (early hH hw)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha.le (by norm_num))
      (expected_nonneg _ _)
  apply le_trans _ (late hH hw)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by unfold reserve; exact le_add_of_nonneg_right (by positivity)) ha.le)
    (expected_nonneg _ _)

end Progressions.Twins
