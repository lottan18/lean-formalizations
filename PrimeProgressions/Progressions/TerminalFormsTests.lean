import Progressions.TerminalFormsStationary
import Progressions.TerminalFormsBlend
import Progressions.PETDescent

/-! The rectangular polynomial forms condition gives every stationary and
terminal estimate simultaneously, for all admissible paths of the descent. -/
open Filter Topology Finset PrimeLattice
open scoped Classical
noncomputable section
namespace Progressions.Rect
open PET Reference Terminal.Forms
variable {ι : Type} {d k W n s N J K H B M L U : ℕ} {P : Family d k}
  {p : ι → Y d} {u t : Finset ι} {r : ι} {ε δ : ℝ}

theorem accuracy (K : ℕ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 8*δ ≤ ε^2 ∧ (1+δ)^K ≤ 2 := by
  have h₁ : ∀ᶠ x : ℝ in 𝓝 0, x < 1 := eventually_lt_nhds (by norm_num)
  have h₂ : ∀ᶠ x : ℝ in 𝓝 0, 8*x < ε^2 :=
    (show ContinuousAt (fun x : ℝ => 8*x) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp; positivity)
  have h₃ : ∀ᶠ x : ℝ in 𝓝 0, (1+x)^K < 2 :=
    (show ContinuousAt (fun x : ℝ => (1+x)^K) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp)
  have hx' : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,ha,hb,hc⟩ := (hx'.and
    ((h₁.and (h₂.and h₃)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨x,hx,ha.le,hb.le,hc.le⟩

lemma second_moment (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 8*δ ≤ ε^2)
    {m : ℕ → ℝ} (hm : ∀ j ≤ 2, |m j - 1| ≤ δ) :
    Real.sqrt (m 0 * (m 2 - 2 * m 1 + m 0)) ≤ ε := by
  have h₀ := abs_le.mp (hm 0 (by decide))
  have h₁ := abs_le.mp (hm 1 (by decide))
  have h₂ := abs_le.mp (hm 2 (by decide))
  apply Real.sqrt_le_iff.mpr
  refine ⟨he.le,le_trans ?_ ha⟩
  calc
    _ ≤ m 0 * (4*δ) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ 2 * (4*δ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

lemma product_faces (hd : 0 < δ) (ha : (1+δ)^K ≤ 2) (hk : s ≤ K)
    {f : Fin s → ℝ} (hf : ∀ γ, |f γ - 1| ≤ δ) :
    ∏ γ, f γ ≤ 2 := by
  apply (le_abs_self _).trans
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _γ : Fin s, (1 + δ) := Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      (fun γ _ => abs_le.mpr (by obtain ⟨h,h'⟩ := abs_le.mp (hf γ); constructor <;> linarith))
    _ = (1+δ)^s := by simp
    _ ≤ (1+δ)^K := pow_le_pow_right₀ (by linarith) hk
    _ ≤ 2 := ha

variable [NeZero N] {ρ : Box d N → ℝ}

theorem terminal_small (hr : Condition (parameters J K) (count K)
    (commonPolynomialDegree P + 1) (W ^ power P J K) L U ρ δ)
    (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 8*δ ≤ ε^2) (hf : (1+δ)^K ≤ 2)
    (hw : 1 < W) (hh : L ≤ H ∧ H ≤ U) (hb : L ≤ B ∧ B ≤ U) (hm : L ≤ M ∧ M ≤ U)
    (hn : n ≤ J) (ht : t.card ≤ K) (h : History P W n p) (hs : Scoped n p)
    (hu : TerminalData u t p r) (e : Labels u r s) :
    terminalError B M H n t p e ρ ≤ ε ∧ terminalFaces B M H n p e ρ ≤ 2 := by
  have hk := labels_le ht hu e
  constructor
  · rw [error_eq p e ρ hu]
    apply second_moment (m:=fun j => rectAverage B M H (list (t:=t) (j:=j) n p e) ρ)
      he hd hd' ha
    exact fun j hj => rect_small hr hb hm hh (card_variables hn hk hj)
      (card_index ht hk hj) (list_good h hw hs hn ht hu e j)
  · rw [faces_eq p e ρ hu]
    apply product_faces hd hf hk
    intro γ
    apply rect_small hr hb hm hh (card_variables hn hk (by decide)) _
      (face_good h hw hs hn ht hu e γ)
    exact (card_corners hk γ).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem finiteTests (P : Family d k) (J K : ℕ) :
    ∃ J' K' D C : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ {W H B M N : ℕ} [NeZero N] {ν : Box d N → ℝ}, 1 < W → 1 ≤ H → H ≤ B → B ≤ M →
      PET.Boundary K H B M (fun x => (ν x + 1)/2) ε → (∀ x, 0 ≤ ν x) →
      Condition J' K' D (W^C) H.sqrt M ν δ →
      PET.FiniteTests P W J K H B M (fun x => (ν x + 1)/2) ε := by
  refine ⟨parameters J K,count K,commonPolynomialDegree P + 1,power P J K,?_⟩
  intro ε he
  obtain ⟨δ,hd,hd',ha,hf⟩ := accuracy K he
  refine ⟨δ,hd,?_⟩
  intro W H B M N _ ν hw _ hb hm hbound hν hr
  have hh := Nat.sqrt_le_self H
  refine ⟨fun x => by have := hν x; positivity,hbound,?_,?_⟩
  · intro ι n t p hn ht h hs hp hu hb' i a _
    have hh' := stationary_small hr.blend hw ⟨hh,hb.trans hm⟩ hn ht h hs hp hu hb' i a
    linarith [(abs_le.mp hh').2]
  · intro ι n s u t p r hn ht h hs _ hu _ e
    exact terminal_small hr.blend he hd hd' ha hf hw ⟨hh,hb.trans hm⟩ ⟨hh.trans hb,hm⟩
      ⟨(hh.trans hb).trans hm,le_rfl⟩ hn ht h hs hu e

end Progressions.Rect
