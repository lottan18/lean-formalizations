import FunctionFieldSarkozy.Coefficient

/-! Lemma 6.1, in the character coordinates of the Ramanujan expansions.
For fixed s and r the admissible lifts differ by characters of modulus
gcd(s,d). Its size is at most |d| |gcd(s,r)| / |r|. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {s d r : K[X]} {χ ρ θ : AddChar K[X] ℂ}

def Period (s : K[X]) (χ : AddChar K[X] ℂ) : Prop := ∀ f, χ (s*f) = 1

omit [Fintype K] in
theorem Period.dvd {t : K[X]} (h : Period s χ) (hd : s ∣ t) : Period t χ := by
  obtain ⟨u,rfl⟩ := hd
  exact fun f => by rw [mul_assoc,h]

omit [Fintype K] in
theorem Period.mul (h : Period s χ) (g : Period s ρ) : Period s (χ*ρ) := by
  intro f
  rw [AddChar.mul_apply,h,g,mul_one]

omit [Fintype K] in
theorem Period.inv (h : Period s χ) : Period s χ⁻¹ :=
  fun f => by rw [AddChar.inv_apply,← mul_neg,h]

omit [Fintype K] in
theorem Period.common (h : Period s χ) (g : Period d χ) : Period (GCDMonoid.gcd s d) χ := by
  change GCDMonoid.gcd s d ∈ periods χ
  rw [Submodule.IsPrincipal.mem_iff_generator_dvd]
  exact dvd_gcd ((Submodule.IsPrincipal.mem_iff_generator_dvd (periods χ)).mp h)
    ((Submodule.IsPrincipal.mem_iff_generator_dvd (periods χ)).mp g)

theorem periodic_card (S : Finset (AddChar K[X] ℂ)) (hs : s ≠ 0) (h : ∀ χ ∈ S, Period s χ) :
    S.card ≤ (Fintype.card K)^s.natDegree := by
  let e := (degreeLTEquiv K s.natDegree).toEquiv
  let : Fintype (degreeLT K s.natDegree) := Fintype.ofEquiv _ e.symm
  let F := fun χ : S => pairing s.natDegree χ.val 1
  have hi : Function.Injective F :=
    fun χ θ he => Subtype.ext (periodic_ext hs (h _ χ.property) (h _ θ.property) he)
  have hh := Fintype.card_le_of_injective F hi
  rw [Fintype.card_coe,AddChar.card_eq,Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin] at hh
  exact hh

omit [Fintype K] in
theorem common_modulus_degree (hs : s ≠ 0) (hd : d ≠ 0) :
    (GCDMonoid.gcd s d).natDegree + (GCDMonoid.lcm s d).natDegree =
      s.natDegree + d.natDegree := by
  have he := gcd_mul_lcm s d
  have h0 := mul_ne_zero hs hd
  have h1 := ne_zero_of_dvd_ne_zero h0 he.dvd
  rw [← natDegree_mul (mul_ne_zero_iff.mp h1).1 (mul_ne_zero_iff.mp h1).2,← natDegree_mul hs hd]
  exact le_antisymm (natDegree_le_of_dvd he.dvd h0) (natDegree_le_of_dvd he.dvd' h1)

theorem lemma_6_1 (S : Finset (AddChar K[X] ℂ)) (hs : s ≠ 0) (hd : d ≠ 0)
    (hr : Denominator ρ r) (h : ∀ χ ∈ S, Period s χ ∧ Period d (χ*ρ)) :
    S.card * (Fintype.card K)^r.natDegree ≤
      (Fintype.card K)^d.natDegree * (Fintype.card K)^(GCDMonoid.gcd s r).natDegree := by
  rcases S.eq_empty_or_nonempty with he | ⟨θ,hθ⟩
  · simp [he]
  let G := GCDMonoid.gcd s d
  let M := GCDMonoid.lcm s d
  have hG : G ≠ 0 := ne_zero_of_dvd_ne_zero hs (gcd_dvd_left _ _)
  have hM : M ≠ 0 := ne_zero_of_dvd_ne_zero (mul_ne_zero hs hd) (lcm_dvd
    (dvd_mul_right _ _) (dvd_mul_left _ _))
  have hθ' := h θ hθ
  have hm : Period M ρ := by
    have h₁ := hθ'.2.dvd (show d ∣ M from dvd_lcm_right _ _)
    have h₂ := hθ'.1.inv.dvd (show s ∣ M from dvd_lcm_left _ _)
    simpa only [inv_mul_cancel_left] using h₂.mul h₁
  have hl : (GCDMonoid.lcm s r).natDegree ≤ M.natDegree :=
    natDegree_le_of_dvd (lcm_dvd (dvd_lcm_left _ _) ((hr.2 _).mp hm)) hM
  have hn : G.natDegree + r.natDegree ≤ d.natDegree + (GCDMonoid.gcd s r).natDegree := by
    have h₁ := common_modulus_degree hs hd
    have h₂ := common_modulus_degree hs hr.1.ne_zero
    unfold G M at *
    omega
  have ht : ∀ χ ∈ S.image (fun χ => χ*θ⁻¹), Period G χ := by
    intro χ hχ
    obtain ⟨φ,hφ,rfl⟩ := mem_image.mp hχ
    have hφ' := h φ hφ
    apply (hφ'.1.mul hθ'.1.inv).common
    rw [show φ * θ⁻¹ = (φ*ρ)*(θ*ρ)⁻¹ by group]
    exact hφ'.2.mul hθ'.2.inv
  have hc := periodic_card _ hG ht
  rw [card_image_of_injective _ (fun _ _ he => mul_right_cancel he)] at hc
  apply (Nat.mul_le_mul_right _ hc).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right Fintype.card_pos hn

end
end FunctionFieldSarkozy.Paper
