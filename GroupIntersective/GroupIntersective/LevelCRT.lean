import GroupIntersective.SquareModuli

/-! The CRT coordinates in (12.7), and the permutation by the first
modulus on the admissible residues modulo the product of squares. -/
noncomputable section
open Finset
namespace GroupIntersective.Sparse

def inverseIndex (R T w : ℕ) : ℕ := ((R:ZMod T)⁻¹ * w).val

theorem inverse_index {R T : ℕ} [NeZero T] (hc : R.Coprime T) (w : ℕ) :
    R * inverseIndex R T w ≡ w [MOD T] := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,inverseIndex,ZMod.natCast_zmod_val,
    ← mul_assoc]
  have hu : IsUnit (R : ZMod T) := ⟨ZMod.unitOfCoprime R hc,ZMod.coe_unitOfCoprime _ _⟩
  rw [ZMod.mul_inv_of_unit _ hu,one_mul]

theorem inverse_lt (R T : ℕ) [NeZero T] (w : ℕ) : inverseIndex R T w < T :=
  ZMod.val_lt _

theorem crt_numerator {R T : ℕ} [NeZero R] [NeZero T] (hc : R.Coprime T) (w : ℕ) :
    T * inverseIndex T R w + R * inverseIndex R T w ≡ w [MOD (R*T)] := by
  have h₁ := inverse_index hc.symm w
  have h₂ := inverse_index hc w
  have hr := h₁.add (dvd_mul_right R (inverseIndex R T w)).modEq_zero_nat
  have ht := (dvd_mul_right T (inverseIndex T R w)).modEq_zero_nat.add h₂
  rw [add_zero] at hr
  rw [zero_add] at ht
  rw [Nat.modEq_iff_dvd,Nat.cast_mul]
  exact hc.isCoprime.mul_dvd (Nat.modEq_iff_dvd.mp hr) (Nat.modEq_iff_dvd.mp ht)

theorem crt_fraction {R T q : ℕ} [NeZero R] [NeZero T] (hc : R.Coprime T)
    (hd : q ∣ R*T) (a : ℕ) :
    let w := lifted R T q a
    ∃ k : ℤ, (a:ℝ)/q = inverseIndex T R w/(R:ℝ) + inverseIndex R T w/(T:ℝ) + k := by
  intro w
  have hr := NeZero.pos R
  have ht := NeZero.pos T
  have hq := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hr ht)
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp (crt_numerator hc w)
  have he : (w:ℝ) - (T*inverseIndex T R w + R*inverseIndex R T w:ℝ) = R*T*(k:ℝ) := by
    exact_mod_cast hk
  have hw : (w:ℝ)*q = a*((R:ℝ)*T) := by exact_mod_cast lifted_mul hd a
  refine ⟨k,?_⟩
  trans (w:ℝ)/(R*T)
  · exact (div_eq_div_iff (by positivity) (by positivity)).mpr hw.symm
  · field_simp
    linarith only [he]

theorem inverse_mem {R q a : ℕ} {B : ℝ} (hq : 0 < q) (ha : a.Coprime q)
    (hr : R = firstModulus (star q) B) :
    let T := secondModulus q B
    inverseIndex R T (lifted R T q a) ∈ numerators (selected q B) := by
  subst R
  intro T
  let : NeZero T := ⟨(second_pos q B).ne'⟩
  rw [numerators,selected_modulus,mem_filter,mem_range]
  refine ⟨inverse_lt _ T _,?_⟩
  intro s hs h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
  have hd : p^2 ∣ T := dvd_prod_of_mem (fun r => r^2) hp
  have hc : (firstModulus (star q) B).Coprime T := coprime_moduli q B
  exact lifted_not_dvd hq ha hp (((inverse_index hc _).dvd_iff hd).mp
    (h.trans (dvd_mul_left _ _)))

theorem hat_periodic (A : Finset ℤ) (x : ℝ) (k : ℤ) :
    indicatorHat A (x+k) = indicatorHat A x := by
  unfold indicatorHat fourierSum
  apply sum_congr rfl
  intro n _
  rw [mul_add,e_add,show -(n:ℝ)*k = (↑(-n*k:ℤ):ℝ) by push_cast;ring,e_int,mul_one]

theorem residue_permutation {S : Finset ℕ} {R : ℕ} [NeZero (modulus S)]
    (hc : R.Coprime (modulus S)) (F : ℕ → ℝ) :
    ∑ v ∈ numerators S, F (R*v % modulus S) = ∑ a ∈ numerators S, F a := by
  apply sum_bij (fun v _ => R*v % modulus S)
  · intro v hv
    obtain ⟨_,hv⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (NeZero.pos _)),?_⟩
    intro s hs h
    have hs' : s ∣ modulus S := dvd_prod_of_mem (fun t => t) hs
    exact hv s hs ((Nat.Coprime.of_dvd_left hs' hc.symm).dvd_of_dvd_mul_left
      ((Nat.dvd_mod_iff hs').mp h))
  · intro v hv w hw he
    have hh : (R:ZMod (modulus S))*v = R*(w:ZMod (modulus S)) := by
      rw [← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
      exact he
    have hu : IsUnit (R:ZMod (modulus S)) :=
      ⟨ZMod.unitOfCoprime R hc,ZMod.coe_unitOfCoprime _ _⟩
    have eh := congrArg ZMod.val (hu.mul_right_inj.mp hh)
    rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hv).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hw).1)] at eh
  · intro w hw
    obtain ⟨hw,ha⟩ := mem_filter.mp hw
    have he := inverse_index hc w
    refine ⟨inverseIndex R (modulus S) w,mem_filter.mpr ⟨mem_range.mpr (inverse_lt _ _ _),?_⟩,?_⟩
    · intro s hs h
      exact ha s hs ((he.dvd_iff (dvd_prod_of_mem (fun t => t) hs)).mp
        (h.trans (dvd_mul_left _ _)))
    · exact Eq.trans he (Nat.mod_eq_of_lt (mem_range.mp hw))
  · intro _ _; rfl

end GroupIntersective.Sparse
