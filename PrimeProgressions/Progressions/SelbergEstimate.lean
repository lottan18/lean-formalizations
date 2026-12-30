import Progressions.SelbergMoment
import Progressions.SelbergProduct
import Progressions.BoxEstimate

/-!
# From the scalar correlation (2.6) to Proposition 2.1

The rectangle may have unequal sides. The lower length is imposed by
the collision moment, and the upper length by the size of the shifts.
The sieve exponent is chosen before the short-scale exponent and both
choices precede the target accuracy.
-/

open Finset Filter Real PrimeLattice.IndependentBases PrimeLattice.BoxDuals
  PrimeLattice.TerminalBoxes
open scoped Classical
noncomputable section
namespace Progressions.Selberg

variable {α σ T : Type} {w u ε δ A Z : ℝ} {d k : ℕ} {χ : ℝ → ℝ}

theorem badMass_le (w : ℕ) (Z : ℝ) (m : σ → ℕ) (q : α → Fin d → MvPolynomial σ ℤ)
    (S : Finset α) (z : ∀ i, Fin (m i)) (i : Fin d) :
    badMass w Z (Rect.shifts m q S z i) ≤ BadPrime.mass (Rect.exceptions w Z m q S z) := by
  unfold badMass BadPrime.mass
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1,i,(mem_filter.mp hp).2⟩

theorem average_product [Fintype T] [Nonempty T] (F b : T → Fin d → ℝ) (B : T → ℝ)
    (ha : 0 ≤ A) (hd : 0 < δ) (hB : ∀ t, 0 ≤ B t) (hb : ∀ t i, b t i ≤ B t)
    (hk : (d:ℝ) * (⌈A⌉₊ * A) ≤ k)
    (hf : ∀ t i, |F t i - 1| ≤ 2*δ + A*(exp (A*b t i) - 1))
    (hm : average (fun t => exp ((k:ℝ)*B t) - 1) ≤ δ)
    (he : ((1+2*δ)^d - 1) + (1+2*δ)^d * δ ≤ ε) :
    |average (fun t => ∏ i, F t i) - 1| ≤ ε := by
  have hh : average (fun t => ∏ i, F t i) - 1 =
      average (fun t => (∏ i, F t i) - 1) := by
    have h := average_const (X := T) (1:ℝ)
    unfold average at h ⊢
    rw [sum_sub_distrib,sub_div,h]
  rw [hh]
  apply (abs_average_le_average_abs _).trans
  apply (average_mono (fun t => product_bound ha hd (hB t) (hb t) hk (hf t))).trans
  rw [BadPrime.average_affine]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hm (by positivity)) _).trans he

theorem main_estimate (h : MainEstimate w χ) (hw : 0 < w) (hw' : w ≤ 1)
    (hχ : Cutoff χ) (hc : ∀ x, |χ x| ≤ A) (d : ℕ) :
    Rect.Estimate d {0} w χ := by
  intro J K D C
  obtain ⟨u₀,hu₀,hcy⟩ := h.cyclic_bound hw hw' hχ hc K
  refine ⟨u₀,hu₀,?_⟩
  intro u hu hu'
  obtain ⟨hu₁,a,ha,hmain⟩ := hcy u hu hu'
  let k := ⌈(d:ℝ) * (⌈a⌉₊ * a)⌉₊ + 1
  have hk : 0 < k := Nat.succ_pos _
  have hka : (d:ℝ) * (⌈a⌉₊ * a) ≤ k :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  filter_upwards [eventually_ge_atTop (4*k+4)] with l hl
  intro ε he
  obtain ⟨δ,hd,ht⟩ := tolerance d he
  have hn := size_large hw hw'
  filter_upwards [hmain δ hd,Rect.eventually_shift_bound hw hw' J D C (2*l^2),
    Rect.eventually_exceptions hw hw' d J K D C hk hd,
    hn.eventually (eventually_gt_atTop 1), hn.eventually (Rect.length_order (show 0 < l by omega))]
    with X hcyclic hshift hex hN hlen
  intro inst v hv β τ _ _ _ hj hK m hm q hq S
  let N := size w X
  let R := (N:ℝ)^u
  let Z := R ^ log R
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hR : 1 < R := Real.one_lt_rpow hN' hu
  have hr : R ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hN'.le hu₁).trans_eq (Real.rpow_one _)
  have hZ : Z ≤ BadPrime.ceiling N := BadPrime.sieve_ceiling hR.le hr
  have hs := (card_le_univ S).trans hK
  have hp (i : τ) : 0 < m i := (Nat.sqrt_pos.mpr hlen.1).trans_le (hm i).1
  have : Nonempty (∀ i, Fin (m i)) := ⟨fun i => ⟨0,hp i⟩⟩
  have hmass := hex l hl hj m (fun i => (hm i).1) q hq S hs Z hZ
  rw [subproduct_eq]
  refine average_product _ (fun z i => badMass (level w X) Z (Rect.shifts m q S z i))
    (fun z => BadPrime.mass (Rect.exceptions (level w X) Z m q S z)) ha hd
    (fun _ => BadPrime.mass_nonneg _) (fun z i => badMass_le _ _ _ _ _ z i) hka ?_ hmass ht
  intro z i
  have hS : Fintype.card S ≤ K := by rw [Fintype.card_coe]; exact hs
  exact hcyclic hS (v i) (coprime_residues hv i) (Rect.shifts m q S z i)
    (fun a => hshift hj m (fun j => (hm j).2) (q a.val i) (hq.bound _ i) z)

end Progressions.Selberg
