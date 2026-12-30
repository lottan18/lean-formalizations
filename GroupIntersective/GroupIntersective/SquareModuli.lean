import GroupIntersective.LevelSignal

/-! The prime-square family and the admissible numerator condition in (12.7). -/
noncomputable section
open Finset
namespace GroupIntersective.Sparse

def squares (P : Finset ℕ) := P.image (fun p => p^2)
def selected (q : ℕ) (B : ℝ) := squares (large q B)
def family (D B : ℝ) (t : ℕ) :=
  squares ((smallPrimes D).filter fun p : ℕ => B < (p:ℝ) ∧ ¬p ∣ t)

variable {q a t p : ℕ} {D B : ℝ}

theorem family_pairwise (D B : ℝ) (t : ℕ) :
    (↑(family D B t) : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hxy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
  exact Nat.coprime_pow_primes 2 2 (mem_smallPrimes.mp (mem_filter.mp hp).1).1
    (mem_smallPrimes.mp (mem_filter.mp hr).1).1 (by intro h; subst r; contradiction)

theorem family_size {x : ℕ} (hx : x ∈ family D B t) :
    0 < x ∧ (x:ℝ) ≤ D^2 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨hpr,hpd⟩ := mem_smallPrimes.mp (mem_filter.mp hp).1
  exact ⟨pow_pos hpr.pos _,by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) hpd _⟩

theorem selected_mem (hq : 0 < q) (hqd : (q:ℝ) ≤ D) (ht : star q = t) :
    selected q B ∈ (family D B t).powersetCard (kappa q B - 1) := by
  apply mem_powersetCard.mpr
  constructor
  · apply image_subset_image
    intro p hp
    obtain ⟨hpr,hd,hb,hn⟩ := large_prime hp
    exact mem_filter.mpr ⟨mem_smallPrimes.mpr ⟨hpr,
      (Nat.cast_le.mpr (Nat.le_of_dvd hq hd)).trans hqd⟩,hb,ht ▸ hn⟩
  · rw [selected,squares,card_image_of_injective _ (Nat.pow_left_injective (by decide : 2 ≠ 0)),
      kappa,Nat.add_sub_cancel]

theorem selected_modulus (q : ℕ) (B : ℝ) : modulus (selected q B) = secondModulus q B := by
  rw [modulus,selected,squares,prod_image (Nat.pow_left_injective (by decide : 2 ≠ 0)).injOn]
  rfl

theorem first_pos {t : ℕ} (ht : t ≠ 0) (B : ℝ) : 0 < firstModulus t B :=
  Nat.mul_pos (Nat.pos_of_ne_zero ht) (prod_pos fun _ hp =>
    pow_pos (mem_smallPrimes.mp hp).1.pos _)

theorem second_pos (q : ℕ) (B : ℝ) : 0 < secondModulus q B :=
  prod_pos fun _ hp => pow_pos (large_prime hp).1.pos _

def lifted (R T q a : ℕ) := a*(R*T/q)

theorem lifted_mul {R T q : ℕ} (hd : q ∣ R*T) (a : ℕ) :
    lifted R T q a*q = a*(R*T) := by rw [lifted,mul_assoc,Nat.div_mul_cancel hd]

theorem lifted_lt {R T q a : ℕ} (hr : 0 < R) (ht : 0 < T)
    (hd : q ∣ R*T) (ha : a < q) : lifted R T q a < R*T := by
  have hq : 0 < q := by omega
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le q)
  rw [lifted_mul hd,mul_comm (R*T)]
  exact Nat.mul_lt_mul_of_pos_right ha (by positivity)

theorem lifted_not_dvd (hq : 0 < q) (ha : a.Coprime q) (hp : p ∈ large q B) :
    ¬p^2 ∣ lifted (firstModulus (star q) B) (secondModulus q B) q a := by
  let R := firstModulus (star q) B
  let P := ∏ r ∈ (large q B).erase p, r^2
  obtain ⟨hpr,hd,_⟩ := large_prime hp
  have hc : p.Coprime (a*R*P) := by
    apply Nat.Coprime.mul_right
    · exact (Nat.Coprime.of_dvd_left hd ha.symm).mul_right
        (hpr.coprime_iff_not_dvd.mpr (first_coprime_large hp))
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    obtain ⟨hne,hr⟩ := mem_erase.mp hr
    exact (Nat.coprime_primes hpr (large_prime hr).1).mpr (Ne.symm hne) |>.pow_right _
  have hprod : secondModulus q B = p^2 * P :=
    (mul_prod_erase _ (fun r => r^2) hp).symm
  rintro ⟨k,hk⟩
  have h := lifted_mul (divide hq B) a
  rw [hk,hprod] at h
  have he : k*q = a*R*P := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p^2 from pow_pos hpr.pos _)
    calc
      _ = p^2*k*q := by ring
      _ = _ := h.trans (by unfold R; ring)
  apply hpr.coprime_iff_not_dvd.mp hc
  rw [← he]
  exact hd.trans (dvd_mul_left q k)

theorem transformed_mem (hq : 0 < q) (ha : a.Coprime q) (B : ℝ) :
    lifted (firstModulus (star q) B) (secondModulus q B) q a % secondModulus q B
      ∈ numerators (selected q B) := by
  rw [numerators,selected_modulus,mem_filter,mem_range]
  refine ⟨Nat.mod_lt _ (second_pos _ _),?_⟩
  intro s hs
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
  have hd : p^2 ∣ secondModulus q B := dvd_prod_of_mem (fun r => r^2) hp
  exact fun h => lifted_not_dvd hq ha hp ((Nat.dvd_mod_iff hd).mp h)

end GroupIntersective.Sparse
