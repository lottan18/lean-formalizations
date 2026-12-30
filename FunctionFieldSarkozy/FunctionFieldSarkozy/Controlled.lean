import FunctionFieldSarkozy.Convolution
import FunctionFieldSarkozy.AllDegrees

/-! Application of the product estimate of §6 with the divisor factors
absorbed into an arbitrary positive exponent. -/
namespace FunctionFieldSarkozy.Paper.Series
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {N X Y : ℕ} {A B D : ℝ} {S T : Series K}

theorem times_controlled (hs : S.Controlled X A) (ht : T.Controlled Y B)
    (hn : X+Y ≤ N) (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) (hD : DivisorLimit K N D) :
    (S.times T).Controlled (X+Y) ((D*D*(A*B))*(D*(((N:ℝ)+1)*Fintype.card K))) := by
  intro ρ hh
  have hρ := times_conductor (fun χ h => (hs χ h).1) (fun χ h => (ht χ h).1) hh
  refine ⟨hρ,?_⟩
  have hρ' : Conductor N ρ := ⟨hρ.monic,hρ.sq,hρ.degree.trans hn⟩
  let U := S.supp.filter (fun χ => χ⁻¹*ρ ∈ T.supp)
  let V := U.image denom
  have hV (s) (h : s ∈ V) : s.Monic ∧ Squarefree s ∧ s.natDegree ≤ N := by
    obtain ⟨χ,hχ,rfl⟩ := mem_image.mp h
    have hχ' := (hs χ (mem_filter.mp hχ).1).1
    exact ⟨hχ'.monic,hχ'.sq,hχ'.degree.trans (by omega)⟩
  let F := fun χ => ‖S.c χ * T.c (χ⁻¹*ρ)‖ * size (denom ρ)
  have hu (χ) (h : χ ∈ U) : denom χ ∈ V := mem_image_of_mem _ h
  have hcoef : ‖(S.times T).c ρ‖ * size (denom ρ) ≤ ∑ χ ∈ U, F χ := by
    simp only [times,← sum_filter]
    unfold F
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (size_pos _).le
  apply hcoef.trans
  rw [← sum_fiberwise_of_maps_to hu]
  let W := fun s : K[X] => size (GCDMonoid.gcd s (denom ρ))/size s
  calc
    _ ≤ ∑ s ∈ V, (D*D*(A*B))*W s := by
      apply sum_le_sum
      intro s h
      obtain ⟨hm,hq,hN⟩ := hV s h
      apply sum_one_denom _ s hm hq hN hρ' ha hb hD
      intro χ hχ
      obtain ⟨hχ',he⟩ := mem_filter.mp hχ
      obtain ⟨hχS,hχT⟩ := mem_filter.mp hχ'
      obtain ⟨hT,hB⟩ := ht _ hχT
      exact ⟨he,hT.sq,hT.monic,he ▸ (hs _ hχS).2,hB⟩
    _ = (D*D*(A*B)) * ∑ s ∈ V, W s := by rw [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (gcd_sum V (fun s h => ⟨(hV s h).1.ne_zero,(hV s h).2.2⟩) hρ.monic hρ.sq).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans _ (hD _ hρ.monic hρ.sq hρ'.degree)
      exact_mod_cast divisorPool_card (denom ρ)

def Sparse (S : ℕ → Series K) (X : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (S N).Controlled (X N) ((Fintype.card K:ℝ)^((N:ℝ)*ε))

theorem divisor_limit (K : Type*) [Field K] [Fintype K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, DivisorLimit K N ((Fintype.card K:ℝ)^((N:ℝ)*ε)) := by
  let q := (Fintype.card K:ℝ)
  have hq : 2 ≤ q := by unfold q; exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  let B := (J K ⌈1/(ε/2)⌉₊:ℝ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*B/ε)] with N hn
  intro s hm hs hd
  calc
    _ ≤ q^((factors s).card:ℝ) := by rw [rpow_natCast]; gcongr
    _ ≤ _ := by
      apply rpow_le_rpow_of_exponent_le (show 1 ≤ q by linarith)
      have h := factors_card hm hs (half_pos hε)
      change ((factors s).card:ℝ) ≤ B + (ε/2)*s.natDegree at h
      linarith [(div_le_iff₀ hε).mp hn,
        mul_le_mul_of_nonneg_left (show (s.natDegree:ℝ) ≤ N by exact_mod_cast hd) hε.le]

theorem Sparse.times {S T : ℕ → Series K} {X Y : ℕ → ℕ}
    (hs : Sparse S X) (ht : Sparse T Y) (hn : ∀ N, X N + Y N ≤ N) :
    Sparse (fun N => (S N).times (T N)) (fun N => X N + Y N) := by
  intro ε hε
  let q := (Fintype.card K:ℝ)
  have hq : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp : 0 < q := by linarith
  have he : 0 < ε/6 := by positivity
  filter_upwards [hs _ he,ht _ he,divisor_limit K he,absorb (2*q) 0 hq he (by positivity),
    eventually_ge_atTop 1] with N hu hv hd hh hN
  let D := q^((N:ℝ)*(ε/6))
  have hD : 0 ≤ D := by unfold D; positivity
  have hw : ((N:ℝ)+1)*q ≤ D := by
    rw [mul_zero,rpow_zero,mul_one,zero_add] at hh
    apply le_trans _ hh
    nlinarith [show (1:ℝ) ≤ N by exact_mod_cast hN]
  intro ρ hρ
  obtain ⟨hc,hc'⟩ := times_controlled hu hv (hn N) hD hD hD hd ρ hρ
  refine ⟨hc,hc'.trans ?_⟩
  calc
    _ ≤ D*D*(D*D)*(D*(D)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hD) (by positivity)
    _ = D^6 := by ring
    _ = _ := by
      unfold D
      rw [← Real.rpow_mul_natCast hp.le]
      push_cast
      congr 1
      ring

end
end FunctionFieldSarkozy.Paper.Series
