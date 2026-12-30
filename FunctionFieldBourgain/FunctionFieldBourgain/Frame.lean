import FunctionFieldBourgain.Major

/-! Section 8. For each fixed frequency and height, all contributing
frames have the same rational center. Their nonnegative Δ values
are distinct, so the oscillatory integral estimate is summable. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {r : ι → ℕ}

/-- Δ = maxᵢ (ord βᵢ + rᵢ n) equals d ≥ 0. -/
def Gap (r : ι → ℕ) (n : ℕ) (β : ι → Torus F) (d : ℕ) :=
  InBox (fun i => r i*n-(d+1)) β ∧ ¬ InBox (fun i => r i*n-d) β

def OscillatoryDecay (F : Type*) [Field F] [Fintype F] (r : ι → ℕ) (A t : ℝ≥0∞) :=
  ∀ n (β : ι → Torus F) d, Gap r n β d → 2*d < n → ‖weyl r n β‖ₑ ≤ A*t^d

def Major (r : ι → ℕ) (n : ℕ) (α : ι → Torus F) :=
  ∃ s, start r s ≤ n ∧ Hit s (wide r n) α

def MinorDecay (F : Type*) [Field F] [Fintype F] (r : ι → ℕ) (A t : ℝ≥0∞) :=
  ∀ n, 0 < n → ∀ α : ι → Torus F, ¬ Major r n α → ‖weyl r n α‖ₑ ≤ A*t^n

def Frame (r : ι → ℕ) (s n : ℕ) (α : ι → Torus F) :=
  start r s ≤ n ∧ Hit s (wide r n) α ∧ ¬ Hit s (widths r n) α

def frameSymbol (r : ι → ℕ) (s n : ℕ) (α : ι → Torus F) :=
  if Frame r s n α then weyl r n α else 0

def minorSymbol (r : ι → ℕ) (n : ℕ) (α : ι → Torus F) :=
  if Major r n α then 0 else weyl r n α

omit [Fintype ι] in
theorem gap_strict (hr : ∀ i, 0 < r i) {m n a b : ℕ} {β : ι → Torus F}
    (hm : Gap r m β a) (hn : Gap r n β b) (h : m < n) : a < b := by
  by_contra! he
  apply hm.2
  intro i
  apply (hn.1 i).mono
  have hi := Nat.mul_lt_mul_of_pos_left h (hr i)
  dsimp
  omega

theorem gap_exists {n : ℕ} {β : ι → Torus F} (hn : 0 < n)
    (h : InBox (wide r n) β) (h' : ¬ InBox (widths r n) β) :
    ∃ d, Gap r n β d ∧ 2*d < n := by
  let P (d : ℕ) := InBox (fun i => r i*n-(d+1)) β
  have hx : ∃ d, P d := ⟨(n-1)/(4*(maxR r)^2),h⟩
  have he := Nat.find_min' hx (show P ((n-1)/(4*(maxR r)^2)) from h)
  refine ⟨Nat.find hx,⟨Nat.find_spec hx,?_⟩,?_⟩
  · intro hu
    by_cases hv : Nat.find hx = 0
    · apply h'
      exact fun i => by simpa [hv,widths] using hu i
    · have hs := Nat.find_min hx (show Nat.find hx - 1 < Nat.find hx by omega)
      apply hs
      unfold P
      rwa [Nat.sub_add_cancel (show 1 ≤ Nat.find hx by omega)]
  · have ht := slack_le r n
    unfold slack at ht
    omega

theorem frame_bound (hr : ∀ i, 0 < r i) {A t B z : ℝ≥0∞}
    (ho : OscillatoryDecay F r A t) (hg : GaussDecay F r B z)
    (s : ℕ) (α : ι → Torus F) (u : Finset ℕ) :
    ∑ n ∈ u, ‖frameSymbol r s n α‖ₑ^2 ≤ (B*z^s * A)^2 * (1-t^2)⁻¹ := by
  let S := u.filter (fun n => Frame r s n α)
  have he : ∑ n ∈ u, ‖frameSymbol r s n α‖ₑ^2 = ∑ n ∈ S, ‖weyl r n α‖ₑ^2 := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    unfold frameSymbol
    split <;> simp
  rw [he]
  rcases S.eq_empty_or_nonempty with hz|⟨j,hj⟩
  · simp [hz]
  obtain ⟨h₀,⟨β,hb,h⟩,_⟩ := (mem_filter.mp hj).2
  have hf (n) (hn : n ∈ S) : start r s ≤ n ∧ InBox (wide r n) (α-β) ∧
      ¬ InBox (widths r n) (α-β) := by
    obtain ⟨h₁,⟨γ,hc,h'⟩,h₂⟩ := (mem_filter.mp hn).2
    have hγ := common_center (mem_centers.mp hc) (mem_centers.mp hb)
      (by simpa [two_mul] using wide_ge hr h₁) (by simpa [two_mul] using wide_ge hr h₀) h' h
    subst γ
    exact ⟨h₁,h',fun h₃ => h₂ ⟨β,hb,h₃⟩⟩
  have hx (n) (hn : n ∈ S) : ∃ d, Gap r n (α-β) d ∧ 2*d < n := by
    obtain ⟨h₁,h₂,h₃⟩ := hf n hn
    exact gap_exists (lt_of_le_of_lt (Nat.zero_le _) ((start_ge r s).trans_le h₁)) h₂ h₃
  choose! d hd using hx
  have hi : Set.InjOn d S := by
    intro m hm n hn heq
    rcases lt_trichotomy m n with h|h|h
    · exact ((gap_strict hr (hd m hm).1 (hd n hn).1 h).ne heq).elim
    · exact h
    · exact ((gap_strict hr (hd n hn).1 (hd m hm).1 h).ne heq.symm).elim
  calc ∑ n ∈ S, ‖weyl r n α‖ₑ^2
    _ ≤ ∑ n ∈ S, (B*z^s * A)^2 * (t^2)^(d n) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨h₁,h₂,_⟩ := hf n hn
      rw [major_arc hr h₁ hb h₂,enorm_mul,← pow_mul,mul_comm 2,pow_mul,← mul_pow,mul_assoc (B*z^s)]
      exact ENNReal.pow_le_pow_left (mul_le_mul' (hg _ _ hb)
        (ho _ _ _ (hd n hn).1 (hd n hn).2))
    _ ≤ _ := by
      rw [← mul_sum,← sum_image (f:=fun j => (t^2)^j) hi,← ENNReal.tsum_geometric]
      exact mul_le_mul_of_nonneg_left (ENNReal.sum_le_tsum _) (by positivity)

end FunctionFieldBourgain
