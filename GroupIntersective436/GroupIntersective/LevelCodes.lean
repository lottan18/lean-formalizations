import GroupIntersective.LevelCRT

/-! Injection of the reduced fractions of a fixed class into the tuples
(S,v,u) used in the level sum. -/
noncomputable section
open Finset
namespace GroupIntersective.Sparse

abbrev Index := Σ _ : Finset ℕ, ℕ × ℕ

def indices (R : ℕ) (Q : Finset ℕ) (d : ℕ) : Finset Index :=
  (Q.powersetCard d).sigma fun S => numerators S ×ˢ range R

def encode (R : ℕ) (B : ℝ) (p : ℕ × ℕ) : Index :=
  let T := secondModulus p.1 B
  let w := lifted R T p.1 p.2
  ⟨selected p.1 B,inverseIndex R T w,inverseIndex T R w⟩

def center (R : ℕ) (z : Index) :=
  (z.2.2:ℝ)/R + z.2.1/(modulus z.1:ℝ)

def InClass (D B : ℝ) (t d : ℕ) (p : ℕ × ℕ) : Prop :=
  p ∈ fractions D ∧ star p.1 = t ∧ kappa p.1 B - 1 = d

variable {D B : ℝ} {t d : ℕ} {p : ℕ × ℕ}

theorem encode_mem (hp : InClass D B t d p) :
    encode (firstModulus t B) B p ∈ indices (firstModulus t B) (family D B t) d := by
  obtain ⟨⟨hq,hqd,_,_,ha⟩,ht,hd⟩ : (2 ≤ p.1 ∧ (p.1:ℝ) ≤ D ∧ 1 ≤ p.2 ∧ p.2 < p.1 ∧
      p.2.Coprime p.1) ∧ star p.1 = t ∧ kappa p.1 B - 1 = d :=
    ⟨mem_fractions.mp hp.1,hp.2⟩
  have hr := first_pos (t:=t) (ht ▸ (star_full p.1).1) B
  let : NeZero (firstModulus t B) := ⟨hr.ne'⟩
  rw [indices,mem_sigma,mem_product,mem_range,← hd]
  exact ⟨selected_mem (by omega) hqd ht,inverse_mem (by omega) ha (by rw [ht]),
    inverse_lt _ _ _⟩

theorem encode_point (hp : InClass D B t d p) :
    ∃ k : ℤ, point p = center (firstModulus t B) (encode (firstModulus t B) B p) + k := by
  obtain ⟨q,a⟩ := p
  obtain ⟨hp,ht,_⟩ := hp
  obtain ⟨hq,_,_,_,_⟩ := mem_fractions.mp hp
  change star q = t at ht
  subst t
  let : NeZero (firstModulus (star q) B) := ⟨(first_pos (star_full q).1 B).ne'⟩
  let : NeZero (secondModulus q B) := ⟨(second_pos _ _).ne'⟩
  simpa only [point,center,encode,selected_modulus] using
    crt_fraction (coprime_moduli q B) (divide (by omega) B) a

theorem fraction_interval (hp : p ∈ fractions D) : point p ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨q,a⟩ := p
  obtain ⟨hq,_,ha,hlt,_⟩ := mem_fractions.mp hp
  change 0 < (a:ℝ)/q ∧ (a:ℝ)/q < 1
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast hlt)⟩

theorem point_unique {z : ℕ × ℕ} (hp : p ∈ fractions D) (hz : z ∈ fractions D)
    (he : point p = point z) : p = z := by
  obtain ⟨q,a⟩ := p
  obtain ⟨r,b⟩ := z
  obtain ⟨hq,_,_,_,ha⟩ := mem_fractions.mp hp
  obtain ⟨hr,_,_,_,hb⟩ := mem_fractions.mp hz
  change (a:ℝ)/q = (b:ℝ)/r at he
  have he' : a*r = b*q := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp he
  have h1 := ha.symm.dvd_of_dvd_mul_left (show q ∣ a*r by rw [he']; exact dvd_mul_left _ _)
  have h2 := hb.symm.dvd_of_dvd_mul_left (show r ∣ b*q by rw [← he']; exact dvd_mul_left _ _)
  have hqr := Nat.dvd_antisymm h1 h2
  subst r
  rw [mul_right_cancel₀ (by omega : q ≠ 0) he']

theorem encode_inj {P : Finset (ℕ × ℕ)} (h : ∀ p ∈ P, InClass D B t d p) :
    Set.InjOn (encode (firstModulus t B) B) (P : Set (ℕ × ℕ)) := by
  intro p hp z hz he
  have hp' := h p hp
  have hz' := h z hz
  obtain ⟨k,hk⟩ := encode_point hp'
  obtain ⟨l,hl⟩ := encode_point hz'
  obtain ⟨hp0,hp1⟩ := fraction_interval hp'.1
  obtain ⟨hz0,hz1⟩ := fraction_interval hz'.1
  rw [he] at hk
  have h1 : k < l+1 := by exact_mod_cast (show (k:ℝ) < (l:ℝ)+1 by linarith)
  have h2 : l < k+1 := by exact_mod_cast (show (l:ℝ) < (k:ℝ)+1 by linarith)
  apply point_unique hp'.1 hz'.1
  rw [hk,hl,show k = l by omega]

theorem energy_crt {P : Finset (ℕ × ℕ)} (h : ∀ p ∈ P, InClass D B t d p)
    (A : Finset ℤ) (ξ : ℝ) :
    let R := firstModulus t B
    (∑ p ∈ P, ‖indicatorHat A (point p + ξ)‖^2) ≤
      ∑ S ∈ (family D B t).powersetCard d, ∑ v ∈ numerators S,
        ∑ u ∈ range R, ‖indicatorHat A (u/(R:ℝ)+(v/(modulus S:ℝ)+ξ))‖^2 := by
  intro R
  let U := indices R (family D B t) d
  let F := fun z => ‖indicatorHat A (center R z + ξ)‖^2
  have hsub : P.image (encode R B) ⊆ U := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact encode_mem (h p hp)
  calc
    _ = ∑ z ∈ P.image (encode R B), F z := by
      rw [sum_image (encode_inj h)]
      apply sum_congr rfl
      intro p hp
      obtain ⟨k,hk⟩ := encode_point (h p hp)
      rw [hk,add_right_comm,hat_periodic]
    _ ≤ ∑ z ∈ U, F z := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ = _ := by
      simp only [U,indices,F,center,sum_sigma,sum_product,add_assoc]

end GroupIntersective.Sparse
