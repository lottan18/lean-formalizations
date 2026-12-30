import Progressions.Restore
import Progressions.ShortProducts
import Progressions.MixedCube
import Progressions.DetectionInput

/-! A replacement for the estimate after (4.10). The number of factors J
is arbitrary. Only two original boxes and a single mixed box are needed,
independently of J. Concatenation is exclusively a bounded-input hypothesis. -/
open Finset
noncomputable section
namespace Progressions.Repair
open Model Progressions.Dual Forms
variable {d N s r M H R : ℕ} [NeZero N] [NeZero s] [NeZero M] [NeZero H] [NeZero R]
  {A : Type} [Fintype A] [Nonempty A]

theorem fixed_checks (q : A → Fin s → Box d N) (b : Fin r → Box d N)
    (nu : Box d N → ℝ) (L : ℕ) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hn : ∀ x, 0 ≤ nu x) (hr : R ≤ H) (he : 12*r*L*(R:ℝ)/H ≤ γ)
    (hmix : Uniform (mixedShift M R q b) nu (mixedSlack s r γ))
    (hdbl : cubeTests M q nu 2 (slack s (Fin 2) γ)) :
    Checks nu (tests H (fun _ : Unit => b)) (tests M q) L (2*γ) := by
  have ho := mixed_proposition_4_1 q b hγ hmix
  have hfix (B) (hB : B ∈ tests R (fun _ : Unit => b)) : |bias nu B| ≤ γ := by
    simpa only [one_mul] using ho _ (tests_one q) B hB
  have hm : mass nu ≤ 2 := by
    have hw := hfix _ (tests_one (M:=R) (fun _ : Unit => b))
    simp only [bias,corr,mul_one,mass_sub,mass_const] at hw
    linarith [(abs_le.mp hw).2]
  have hc : γ + 12*r*L*(R:ℝ)/H ≤ 2*γ := by linarith
  constructor
  · intro j hj U hu
    exact (short_orthogonal b hr hn hm hfix j hj U hu).trans hc
  · intro D hD j hj U hu
    have hh := short_products b hr hn hm (tests_bound q D hD) (ho D hD) j hj U hu
    unfold pair
    simp only [mul_assoc]
    exact hh.trans hc
  · intro D hD
    have hh := Dual.proposition_4_1 q hγ (hdbl (Fin 2) (by simp))
      (fun _ => D) (fun _ => hD)
    simpa only [prod_const,card_univ,Fintype.card_fin,pow_two] using
      hh.trans (show γ ≤ 2*γ by linarith)

/-- Orthogonality at every requested product order J. The two forms
hypotheses have dimensions 2s and s+r. Only the required accuracy and
the ratio R/H vary with J after s,r have been fixed. -/
theorem proposition_4_1 (s r J : ℕ) [NeZero s] {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ κ : ℝ, 0 < κ → ∃ L : ℕ, ∃ γ : ℝ, 0 < γ ∧
    ∀ d N M H R : ℕ, ∀ [NeZero N] [NeZero M] [NeZero H] [NeZero R],
    ∀ {A : Type} [Fintype A] [Nonempty A], ∀ (q : A → Fin s → Box d N)
      (b : Fin r → Box d N) (nu : Box d N → ℝ),
    (∀ x, 0 ≤ nu x) → R ≤ H → 12*r*L*(R:ℝ)/H ≤ γ →
    Concatenation M H q b a κ →
    Uniform (mixedShift M R q b) nu γ → cubeTests M q nu 2 γ →
    Orthogonal nu (tests M q) J η := by
  obtain ⟨a,ha,h⟩ := restore J hη
  refine ⟨a,ha,?_⟩
  intro κ hκ
  obtain ⟨L,δ,hδ,hh⟩ := h κ hκ
  let z := min 1 (δ/2)
  have hz : 0 < z := by unfold z; positivity
  have h2 : 2*z ≤ δ := by linarith [show z ≤ δ/2 from min_le_right _ _]
  let γ := min z (min (mixedSlack s r z) (slack s (Fin 2) z))
  have hg : 0 < γ := by unfold γ mixedSlack slack; positivity
  refine ⟨L,γ,hg,?_⟩
  intro d N M H R hN hM hH hR A hA hA' q b nu hn hr he hconc hmix hdbl
  have hγ : γ ≤ z := min_le_left _ _
  have hγ' : γ ≤ mixedSlack s r z := (min_le_right _ _).trans (min_le_left _ _)
  have hγ'' : γ ≤ slack s (Fin 2) z := (min_le_right _ _).trans (min_le_right _ _)
  have hc := fixed_checks q b nu L hz (min_le_left _ _) hn hr (he.trans hγ)
    (fun U => (hmix U).trans hγ') (fun I _ _ hi U => (hdbl I hi U).trans hγ'')
  have hm : mass nu ≤ 2 := by
    have ht := mixed_proposition_4_1 q b hz (M:=M) (R:=R) (nu:=nu)
      (fun U => (hmix U).trans hγ') _ (tests_one q) _ (tests_one _)
    simp only [bias,corr,mul_one,mass_sub,mass_const] at ht
    linarith [(abs_le.mp ht).2,show z ≤ 1 from min_le_left _ _]
  exact hh d N nu _ _ hn hm (tests_bound (fun _ : Unit => b)) (tests_bound q)
    (detects_of_concatenation q b ha hconc)
    ⟨fun j hj U hu => (hc.fixed j hj U hu).trans h2,
      fun D hD j hj U hu => (hc.mixed _ hD j hj U hu).trans h2,
      fun D hD => (hc.double _ hD).trans h2⟩

end Progressions.Repair
