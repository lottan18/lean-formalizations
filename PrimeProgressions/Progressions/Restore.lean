import Progressions.Weighted

open Finset
noncomputable section
namespace Progressions.Repair
open Model
variable {d N : ℕ} [NeZero N]
local notation "G" => Box d N

variable {F S : Set (Box d N → ℝ)} {nu : Box d N → ℝ}
  {K J : ℕ} {C γ z η : ℝ}

/-- The three bounded-complexity estimates used in the repair.
F denotes the common fixed-direction tests, S the original tests. -/
structure Checks (nu : G → ℝ) (F S : Set (G → ℝ)) (L : ℕ) (γ : ℝ) : Prop where
  fixed : small (fun x => nu x - 1) F L γ
  mixed : ∀ D ∈ S, small (fun x => (nu x-1)*D x) F L γ
  double : ∀ D ∈ S, |bias nu (fun x => D x*D x)| ≤ γ

theorem small.restrict (h : small (fun x => nu x-1) F J γ) (hk : K ≤ J) :
    small (fun x => nu x-1) F K γ :=
  fun j hj U hu => h j (hj.trans hk) U hu

theorem recover (hz : 0 < z) (hc : 1 ≤ C) (hγ : 0 < γ)
    (h1 : (C+1)^2*γ ≤ z^2) (h2 : C^J*γ ≤ η/2) (h3 : 2^J*J*(8*z) ≤ η/2)
    (hn : ∀ x, 0 ≤ nu x) (hm : mass nu ≤ 2) (hs : ∀ D ∈ S, unit D)
    (ha : ∀ D ∈ S, ∃ P, controlled F K C P ∧ closeTest (z^2) D P)
    (h : Checks nu F S ((J+2)*K) γ) : Orthogonal nu S J η := by
  have hc0 := zero_le_one.trans hc
  have hkk : K + K ≤ (J+2)*K := by rw [add_mul,two_mul]; omega
  intro j hj D hd
  choose P hp he using fun i => ha _ (hd i)
  have hw (i) : mass (fun x => (nu x+1)*|D i x - P i x|) ≤ 8*z := by
    apply weighted_error hz hn hm
    have hh := weighted_square (hp i) hc hγ.le (he i)
      (h.fixed.restrict hkk)
      (fun k hk U hu => h.mixed _ (hd i) k (by omega) U hu) (h.double _ (hd i))
    linarith
  have hdiff := weighted_product D P hn (fun i => hs _ (hd i)) (fun i => (he i).1) hw
  have hp' : |bias nu (fun x => ∏ i, P i x)| ≤ C^j*γ :=
    controlled_prod P hp hc0 _ _ hγ.le
      (h.fixed.restrict (Nat.mul_le_mul_right K (by omega)))
  have hf : C^j*γ ≤ C^J*γ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hj) hγ.le
  have he' : (2:ℝ)^j*j*(8*z) ≤ 2^J*J*(8*z) := by gcongr; norm_num
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hp').1,(abs_le.mp hdiff).1],
    by linarith [(abs_le.mp hp').2,(abs_le.mp hdiff).2]⟩

theorem select_error (J : ℕ) (hη : 0 < η) :
    ∃ z : ℝ, 0 < z ∧ z^2 ≤ 1 ∧ 2^J*J*(8*z) ≤ η/2 := by
  let z := min 1 (η/2/((2:ℝ)^J*J*8+1))
  have hz : 0 < z := by unfold z; positivity
  have ht := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^J*J*8+1)).mp
    (show z ≤ η/2/((2:ℝ)^J*J*8+1) from min_le_right _ _)
  exact ⟨z,hz,pow_le_one₀ hz.le (min_le_left _ _),by linarith⟩

/-- Only a bounded function is submitted to the detection hypothesis.
No high-order uniformity of the weight is assumed. -/
theorem restore (J : ℕ) (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ κ : ℝ, 0 < κ → ∃ L : ℕ, ∃ γ : ℝ, 0 < γ ∧
    ∀ d N : ℕ, ∀ [NeZero N], ∀ (nu : Box d N → ℝ) (F S : Set (Box d N → ℝ)),
      (∀ x, 0 ≤ nu x) → mass nu ≤ 2 → (∀ B ∈ F, unit B) → (∀ D ∈ S, unit D) →
      (∀ D ∈ S, detects D F a κ) → Checks nu F S L γ → Orthogonal nu S J η := by
  obtain ⟨z,hz,hz',hz''⟩ := select_error J hη
  refine ⟨z^2,by positivity,?_⟩
  intro κ hκ
  obtain ⟨K,C,hC,happ⟩ := approximation (by positivity) hz' hκ
  have hc := zero_lt_one.trans_le hC
  let γ := min (z^2/(C+1)^2) (η/2/C^J)
  have hγ : 0 < γ := by unfold γ; positivity
  have h1 : (C+1)^2*γ ≤ z^2 := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact min_le_left _ _
  have h2 : C^J*γ ≤ η/2 := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  refine ⟨(J+2)*K,γ,hγ,?_⟩
  intro d N hN nu F S hn hm hf hs hd ht
  exact recover hz hC hγ h1 h2 hz'' hn hm hs
    (fun D hD => happ d N F D hf (hs _ hD) (hd _ hD)) ht

end Progressions.Repair
