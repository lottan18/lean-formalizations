import Progressions.Majorant
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.BigOperators

/-! Simultaneously avoid all forbidden shifts modulo each small prime.
The constant from the finitely many collisions depends only on the tuple. -/
open Finset
noncomputable section
namespace Progressions

def allowed (H : Finset ℕ) (W : ℕ) : Finset ℕ := by
  classical
  exact (range W).filter fun b => ∀ p : ℕ, p.Prime → p ∣ W → ∀ h ∈ H, ¬p ∣ b+h

variable {H S : Finset ℕ} {p W : ℕ}
theorem allowed_mem {b : ℕ} : b ∈ allowed H W ↔
    b < W ∧ ∀ p : ℕ, p.Prime → p ∣ W → ∀ h ∈ H, ¬p ∣ b+h := by
  classical
  simp [allowed]

theorem allowed_reduce {b : ℕ} (h : b ∈ allowed H W) {v : ℕ} (hv : 0 < v)
    (hd : v ∣ W) : b % v ∈ allowed H v := by
  refine allowed_mem.mpr ⟨Nat.mod_lt _ hv,fun p hp hpv a ha hpa => ?_⟩
  have he : b % v ≡ b [MOD p] := Nat.mod_mod_of_dvd _ hpv
  exact (allowed_mem.mp h).2 p hp (hpv.trans hd) a ha
    (((he.add_right a).dvd_iff (dvd_refl p)).mp hpa)

theorem allowed_mul (H : Finset ℕ) (hp : 0 < p) (hw : 0 < W) (hc : p.Coprime W) :
    (allowed H (p*W)).card ≤ (allowed H p).card * (allowed H W).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun b => (b % p,b % W))
  · intro b hb
    exact mem_product.mpr ⟨allowed_reduce hb hp (dvd_mul_right _ _),
      allowed_reduce hb hw (dvd_mul_left _ _)⟩
  · intro a ha b hb he
    have he' := (Nat.modEq_and_modEq_iff_modEq_mul (a:=a) (b:=b) hc).mp
      ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    exact he'.eq_of_lt_of_lt (allowed_mem.mp ha).1 (allowed_mem.mp hb).1

theorem allowed_prime (hp : p.Prime) (hh : ∀ h ∈ H, h < p) :
    (allowed H p).card + H.card ≤ p := by
  let f := fun h : ℕ => (p-h)%p
  have hf (h : ℕ) (ha : h ∈ H) : p ∣ f h + h := by
    have he : f h ≡ p-h [MOD p] := Nat.mod_mod _ _
    rw [(he.add_right h).dvd_iff (dvd_refl _),Nat.sub_add_cancel (hh h ha).le]
  have hin : Set.InjOn f H := by
    intro a ha b hb he
    have ea := Nat.modEq_zero_iff_dvd.mpr (hf a ha)
    have eb := Nat.modEq_zero_iff_dvd.mpr (hf b hb)
    rw [he] at ea
    exact (Nat.ModEq.add_left_cancel' _ (ea.trans eb.symm)).eq_of_lt_of_lt (hh a ha) (hh b hb)
  have hd : Disjoint (allowed H p) (H.image f) := by
    apply disjoint_left.mpr
    intro b hb hi
    obtain ⟨h,ha,rfl⟩ := mem_image.mp hi
    exact (allowed_mem.mp hb).2 p hp (dvd_refl _) h ha (hf h ha)
  have hs : allowed H p ∪ H.image f ⊆ range p := by
    intro b hb
    rcases mem_union.mp hb with ha|ha
    · exact mem_range.mpr (allowed_mem.mp ha).1
    obtain ⟨h,_,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  simpa only [card_union_of_disjoint hd,card_image_of_injOn hin,card_range] using card_le_card hs

def correction (H : Finset ℕ) (p : ℕ) : ℝ :=
  if p ≤ H.sup id then (max 1 (p:ℝ))^H.card else 1

theorem correction_ge (H : Finset ℕ) (p : ℕ) : 1 ≤ correction H p := by
  unfold correction
  split
  · exact one_le_pow₀ (le_max_left _ _)
  · exact le_rfl

theorem prime_factor_bound (H : Finset ℕ) (hp : p.Prime) :
    ((allowed H p).card:ℝ) ≤ correction H p * p * ((p.totient:ℝ) / p)^H.card := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le,Nat.cast_one]
  by_cases h : p ≤ H.sup id
  · have hh : (allowed H p).card ≤ p := by
      simpa using card_le_card (show allowed H p ⊆ range p from
        fun b hb => mem_range.mpr (allowed_mem.mp hb).1)
    apply (Nat.cast_le.mpr hh).trans
    rw [correction,if_pos h,max_eq_right hp1,mul_comm _ (p:ℝ),mul_assoc,
      ← mul_pow,mul_div_cancel₀ _ hp0.ne']
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact le_mul_of_one_le_right hp0.le (one_le_pow₀ (by linarith))
  · have hh := allowed_prime hp (H:=H) (fun a ha =>
      (le_sup (f:=id) ha).trans_lt (lt_of_not_ge h))
    have hh' : ((allowed H p).card:ℝ) + H.card ≤ p := by exact_mod_cast hh
    have he : (-2:ℝ) ≤ -(1/(p:ℝ)) := by
      have : (1:ℝ) / p ≤ 1 := (div_le_one hp0).mpr hp1
      linarith
    rw [correction,if_neg h,one_mul,show ((p:ℝ)-1)/p = 1 + -(1/(p:ℝ)) by field_simp;ring]
    apply le_trans _ (mul_le_mul_of_nonneg_left (one_add_mul_le_pow he H.card) hp0.le)
    rw [show (p:ℝ) * (1 + H.card * -(1/(p:ℝ))) = p - (H.card:ℝ) by field_simp;ring]
    linarith

def residueCost (H : Finset ℕ) := ∏ p ∈ range (H.sup id + 1), correction H p

theorem residueCost_one (H : Finset ℕ) : 1 ≤ residueCost H :=
  one_le_prod fun p _ => correction_ge H p

theorem raw_residues (H : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    let U := ∏ p ∈ S, p
    ((allowed H U).card:ℝ) ≤ (∏ p ∈ S, correction H p) * U * ((U.totient:ℝ)/U)^H.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h1 : allowed H 1 ⊆ range 1 := fun _ hb => mem_range.mpr (allowed_mem.mp hb).1
    simpa using (Nat.cast_le (α:=ℝ)).mpr (card_le_card h1)
  | @insert p S hp ih =>
    have hs' : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hpp := hs p (mem_insert_self _ _)
    let U := ∏ q ∈ S, q
    have hu : 0 < U := prod_pos fun q hq => (hs' q hq).pos
    have hc : p.Coprime U := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hpp (hs' q hq)).mpr (fun he => hp (he.symm ▸ hq))
    simp only [prod_insert hp]
    apply le_trans (Nat.cast_le.mpr (allowed_mul H hpp.pos hu hc))
    rw [Nat.cast_mul]
    apply (mul_le_mul (prime_factor_bound H hpp) (ih hs') (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans (prime_factor_bound H hpp))).trans
    rw [Nat.totient_mul hc,Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm,mul_pow]
    exact le_of_eq (by ring)

theorem residue_count (H : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    let U := ∏ p ∈ S, p
    ((allowed H U).card:ℝ) ≤ residueCost H * U * ((U.totient:ℝ)/U)^H.card := by
  have hcost : (∏ p ∈ S, correction H p) ≤ residueCost H := by
    let T := range (H.sup id + 1)
    have he : (∏ p ∈ S, correction H p) = ∏ p ∈ S ∩ T, correction H p := by
      symm
      refine prod_subset inter_subset_left (fun p hp hpt => ?_)
      have h : ¬p ≤ H.sup id := fun h => hpt (mem_inter.mpr ⟨hp,mem_range.mpr (by omega)⟩)
      simp [correction,h]
    rw [he]
    exact prod_le_prod_of_subset_of_one_le inter_subset_right (fun p _ => zero_le_one.trans (correction_ge H p)) (fun p _ _ => correction_ge H p)
  refine (raw_residues H hs).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost (by positivity))
    (by positivity)

end Progressions
