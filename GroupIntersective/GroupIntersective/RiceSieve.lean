import GroupIntersective.RiceSift

/-! # Fundamental lemma for the weighted minor-arc sum -/
noncomputable section
namespace GroupIntersective.Rice
open Finset Polynomial Real GroupIntersective.Sieve
open scoped Classical

theorem sifted_phase {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
    ∀ (ℓ : ℕ), 0 < ℓ → ∀ N θ L U D s : ℝ, 0 < N → 0 < U → 1 ≤ L →
      1 ≤ D → 1 ≤ s → 2*U = D^(1/s) → Twists (auxiliary hi ℓ) N θ L →
      ‖weylSum (auxiliary hi ℓ) U N θ‖ ≤ C * (exp (-s)*N + B*D^2*L) := by
  obtain ⟨B,hB,hM⟩ := modulus_le hi hk
  obtain ⟨A,hA,hDim⟩ := equation_A_1 hi hk
  obtain ⟨C,hC,hfund⟩ := fundamentalLemma ((h.natDegree-1:ℕ):ℝ) A
    (by exact_mod_cast (show 1 ≤ h.natDegree-1 by omega)) hA
  refine ⟨4*C,2*B,by positivity,by positivity,?_⟩
  intro ℓ hℓ N θ L U D s hN hU hL hD hs he ht
  let f := auxiliary hi ℓ
  let G := g f U 1
  let Z := E f U 1 0
  let I := Icc 1 ⌊N⌋
  let M := N * V G (2*U)
  let R := C * (exp (-s)*N + (2*B:ℝ)*D^2*L)
  have hd : 2 ≤ f.natDegree := by unfold f; rwa [auxiliary_degree hi hℓ]
  have hi' : I.filter (sifted Z (2*U)) = I.filter (W f U) := by
    ext n
    simp only [mem_filter,Z,sifted_iff hU (sieve_one hd U).2.1,Nat.cast_one,one_mul,zero_add]
  let S := I.filter (W f U)
  have bound (χ : ℂ →+ ℝ) (hχ : ∀ z, |χ z| ≤ ‖z‖) :
      |(S.card:ℝ) + χ (weylSum f U N θ) - M| ≤ R := by
    let a := fun n => 1 + χ (wave f θ n)
    let r := fun d => (∑ n ∈ I with joint Z d n, a n) - N * primeMass G d
    have ha : ∀ n ∈ I, 0 ≤ a n := by
      intro n _
      have hh := (abs_le.mp ((hχ _).trans_eq (show ‖wave f θ n‖ = 1 from e_norm _))).1
      unfold a
      linarith
    have hh := hfund s D (2*U) G Z I a N r hs hD he (fun _ hp => g_bounds hd _ _ hp)
      (hDim ℓ hℓ U 1) ha hN (fun _ _ => by unfold r; ring)
    rw [hi'] at hh
    have he' : (∑ n ∈ S, a n) = (S.card:ℝ) + χ (weylSum f U N θ) := by
      simp only [a,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← map_sum]
      rfl
    rw [← he']
    exact hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_of_le_one_right (by positivity) (V_bounds hd U 1 (2*U)).2)
        (projected_sum hN hd ht hL hD (hM ℓ hℓ) χ hχ)) hC.le)
  have h0 := bound 0 (fun _ => by simp)
  simp only [AddMonoidHom.zero_apply,add_zero] at h0
  have project (χ : ℂ →+ ℝ) (hχ : ∀ z, |χ z| ≤ ‖z‖) :
      |χ (weylSum f U N θ)| ≤ 2*R := by
    have h1 := bound χ hχ
    rw [abs_le] at h0 h1 ⊢
    constructor <;> linarith
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  apply (add_le_add (project Complex.reAddGroupHom Complex.abs_re_le_norm)
    (project Complex.imAddGroupHom Complex.abs_im_le_norm)).trans
  unfold R
  exact le_of_eq (by ring)

end GroupIntersective.Rice
