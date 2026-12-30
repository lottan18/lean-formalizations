import GroupIntersective.DenseFiber

/-! The second alternative of the arithmetic level inequality lifts
to one residue class modulo R times the product of the selected moduli. -/
noncomputable section
open Real Finset
namespace GroupIntersective.Sparse

variable {R : ℕ} [NeZero R] {X : ℝ} {A : Finset ℤ}

def embed {R : ℕ} (X : ℝ) (b : ZMod R) (x : ℤ) := lift b (start X b+x)

theorem embed_injective (X : ℝ) (b : ZMod R) : Function.Injective (embed X b) := by
  intro x y h
  exact add_left_cancel (lift_injective b h)

theorem embed_equiv (X : ℝ) (b : ZMod R) (x r : ℤ) (T : ℕ) :
    (embed X b x : ZMod (R*T)) = (embed X b r : ZMod (R*T)) ↔ x ≡ r [ZMOD (T:ℤ)] := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,Int.modEq_iff_dvd,Nat.cast_mul,
    show embed X b r - embed X b x = R*(r-x) by unfold embed lift; ring,
    mul_dvd_mul_iff_left (by exact_mod_cast NeZero.ne R : (R:ℤ) ≠ 0)]

theorem embed_fiber (b : ZMod R) (hx : 0 ≤ X) (S : Finset ℕ) (r : ℤ) :
    fiber (box X) (embed X b r : ZMod (R*modulus S)) =
      (arithmeticFiber (length X b) S r).image (embed X b) := by
  ext n
  rw [fiber,mem_filter,mem_image]
  constructor
  · rintro ⟨hn,hc⟩
    have hb : (n:ZMod R) = b := by
      have h := congrArg (ZMod.castHom (dvd_mul_right R (modulus S)) (ZMod R)) hc
      simpa [embed,lift,cast_rep] using h
    let x := (n-representative b)/(R:ℤ) - start X b
    have he : embed X b x = n := by
      rw [embed,show start X b+x = (n-representative b)/(R:ℤ) from add_sub_cancel _ _,lift_div hb]
    refine ⟨x,mem_filter.mpr ⟨(translate_interval b hx x).mpr (mem_slice.mpr ?_),
      (embed_equiv X b x r _).mp ?_⟩,he⟩
    · change embed X b x ∈ box X
      rwa [he]
    · rwa [he]
  · rintro ⟨x,hm,rfl⟩
    obtain ⟨hm,hr⟩ := mem_filter.mp hm
    exact ⟨mem_slice.mp ((translate_interval b hx x).mp hm),(embed_equiv X b x r _).mpr hr⟩

theorem dense_signal (b : ZMod R) (hx : 0 ≤ X) (S : Finset ℕ) (r : ℤ)
    {ξ β : ℝ} (hβ : 0 ≤ β)
    (hd : let P := arithmeticFiber (length X b) S r
          β < (∑ x ∈ P, ‖signal A X ξ b x‖) / P.card) :
    DenseFiber A X (R*modulus S) β := by
  let P := arithmeticFiber (length X b) S r
  let U := P.filter fun x => start X b + x ∈ slice A b
  have he : (∑ x ∈ P, ‖signal A X ξ b x‖) = (U.card:ℝ) := by
    simp [signal,apply_ite norm,e_norm,U]
  change β < (∑ x ∈ P, ‖signal A X ξ b x‖) / P.card at hd
  rw [he] at hd
  have hpos : 0 < (P.card:ℝ) := by
    by_contra! h
    have he' := le_antisymm h (Nat.cast_nonneg P.card)
    rw [he',div_zero] at hd
    exact hd.not_ge hβ
  refine ⟨(embed X b r : ZMod (R*modulus S)),?_⟩
  rw [embed_fiber b hx,card_image_of_injective _ (embed_injective X b)]
  apply ((lt_div_iff₀ hpos).mp hd).trans_le
  apply Nat.cast_le.mpr
  rw [← card_image_of_injective U (embed_injective X b)]
  apply card_le_card
  intro n hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hh⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_slice.mp hh,(embed_equiv X b x r _).mpr (mem_filter.mp hp).2⟩

end GroupIntersective.Sparse
