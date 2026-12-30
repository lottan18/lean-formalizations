import LottTheorems.Simplex.Count
import LottTheorems.Simplex.Representation

/-! # Transfer of Kitaoka's representation estimate to the full box
Lemma 5.1 of arXiv:2609.13126v4. The named arithmetic input is quantified
over the actual integral Gram representations. All steps that transfer it
to the paper's weighted count are explicit.
-/
namespace LottTheorems.Simplex
noncomputable section
open Finset

/-- Displacements from the first vertex of the reference simplex. -/
def anchoredRows {k d : ℕ} (Δ : Fin (k+1) → Point d) (i : Fin k) : Point d :=
  Δ i.succ - Δ 0

private def paddedRows {k d : ℕ} (m : Fin k → Point d) : Fin (k+1) → Point d :=
  Fin.cons 0 m

private def placeTuple {k d : ℕ} (x : Point d) (m : Fin k → Point d) (i : Fin (k+1)) : Point d :=
  x + paddedRows m i

private theorem place_edges {k d n : ℕ} (Δ : Fin (k+1) → Point d) (x : Point d)
    (m : Fin k → Point d) (h : GramRepresentation (anchoredRows Δ) m n) (i j : Fin (k+1)) :
    sqDist (placeTuple x m i) (placeTuple x m j) = (n : ℤ)*sqDist (Δ i) (Δ j) := by
  have hp : GramRepresentation (fun i => Δ i - Δ 0) (paddedRows m) n := by
    intro a b
    cases a using Fin.cases <;> cases b using Fin.cases
    · simp [paddedRows,latticeDot]
    · simp [paddedRows,latticeDot]
    · simp [paddedRows,latticeDot]
    · exact h _ _
  have he := ((gramRepresentation_iff_edges _ _).mp hp).2 i j
  have h₁ : sqDist (placeTuple x m i) (placeTuple x m j) =
      latticeDistanceSq (paddedRows m i) (paddedRows m j) := by
    unfold sqDist placeTuple latticeDistanceSq latticeDot
    apply sum_congr rfl
    intro t _
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have h₂ : latticeDistanceSq (Δ i-Δ 0) (Δ j-Δ 0) = sqDist (Δ i) (Δ j) := by
    unfold sqDist latticeDistanceSq latticeDot
    apply sum_congr rfl
    intro t _
    simp only [Pi.sub_apply]
    ring
  simpa only [h₁, h₂] using h₁.trans he

/-- Every interior basepoint and every integral representation determine a distinct
configuration. The interior box has side length N−2DR. -/
theorem interior_card_mul_gram_le {k d N n D R : ℕ} (Δ : Fin (k+1) → Point d)
    (hD : ∀ i, 2 * latticeDot (anchoredRows Δ i) (anchoredRows Δ i) ≤ (D : ℤ)^2)
    (hn : n < 2*R^2) (hN : 2*D*R ≤ N) :
    (N-2*D*R)^d * gramRepresentationCount (anchoredRows Δ) n ≤ (configurationTuples Δ N n).card := by
  let X := ↑(box d (N-2*D*R))
  let M := {m : Fin k → Point d // GramRepresentation (anchoredRows Δ) m n}
  let shift (x : X) : Point d := fun t => x.val t + (D:ℤ)*R
  let place (a : X × M) := placeTuple (shift a.1) a.2.val
  have hN' : ((N-2*D*R : ℕ) : ℤ) = (N:ℤ)-2*D*R := by push_cast [Nat.cast_sub hN] <;> ring
  have hm (a : X × M) : place a ∈ configurationTuples Δ N n := by
    apply mem_configurationTuples.mpr
    constructor
    · intro i
      apply mem_box.mpr
      intro t
      have hx := mem_box.mp a.1.property t
      rw [hN'] at hx
      have hzero : 0 ≤ (D:ℤ)*R := by positivity
      cases i using Fin.cases with
      | zero =>
        simp only [place, placeTuple, paddedRows, Fin.cons_zero, add_zero, shift]
        constructor <;> linarith
      | succ j =>
        have hb := gramRepresentation_coord_bound a.2.property hn hD j t
        simp only [place, placeTuple, paddedRows, Fin.cons_succ, Pi.add_apply, shift]
        constructor <;> linarith
    · exact place_edges Δ (shift a.1) a.2.val a.2.property
  let f (a : X × M) : ↑(configurationTuples Δ N n) := ⟨place a,hm a⟩
  have hf : Function.Injective f := by
    intro a b hab
    have he (i : Fin (k+1)) (t : Fin d) := congrArg (fun c : ↑(configurationTuples Δ N n) => c.val i t) hab
    have hx : a.1.val = b.1.val := by
      funext t
      simpa [f, place, placeTuple, shift, paddedRows] using he 0 t
    have hy : a.2.val = b.2.val := by
      funext i t
      simpa [f, place, placeTuple, shift, paddedRows, hx] using he i.succ t
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  have hc := Nat.card_le_card_of_injective f hf
  simpa only [X, M, Nat.card_prod, Nat.card_eq_finsetCard, card_box, gramRepresentationCount] using hc

/-- Kitaoka's representation-number lower bound, in the form used by §5.
The external arithmetic estimate is kept as an explicit proposition. -/
def KitaokaLowerBound {k d : ℕ} (Δ : Fin (k+1) → Point d) : Prop :=
  ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    c * (n : ℝ)^(((k*(d-(k+1)) : ℕ) : ℝ)/2) ≤ (gramRepresentationCount (anchoredRows Δ) n : ℝ)

/-- Lemma 5.1 from the classical Kitaoka estimate. The parameters c,D,n₀
depend only on the fixed simplex and the dimension. -/
theorem weightedCount_one_lower_of_kitaoka {k d : ℕ} (Δ : Fin (k+1) → Point d)
    (hK : KitaokaLowerBound Δ) :
    ∃ c > (0 : ℝ), ∃ D n₀ : ℕ, ∀ N R : ℕ, 0 < R → n₀ ≤ R^2 → 4*D*R ≤ N →
      c * (N:ℝ)^d * (R:ℝ)^(k*(d-(k+1))) ≤ weightedCount Δ N R (fun _ _ => 1) := by
  obtain ⟨b,hb,n₀,hbnd⟩ := hK
  obtain ⟨D,hD⟩ := exists_gramDiameter (anchoredRows Δ)
  refine ⟨b / 2^d, by positivity, D, n₀, ?_⟩
  intro N R hR hn₀ hN
  let E := k*(d-(k+1))
  have h2N : 2*D*R ≤ N := by nlinarith only [hN, Nat.zero_le (D*R)]
  have hNsmall : (N:ℝ)/2 ≤ ((N-2*D*R:ℕ):ℝ) := by
    have hz : (4:ℝ)*D*R ≤ N := by exact_mod_cast hN
    rw [Nat.cast_sub h2N]
    push_cast
    linarith
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  have hpow (n : ℕ) (hn : R^2 ≤ n) : (R:ℝ)^E ≤ (n:ℝ)^((E:ℝ)/2) := by
    have he : (((R:ℝ)^2 : ℝ)^((E:ℝ)/2)) = (R:ℝ)^E := by
      rw [← Real.rpow_natCast_mul hR'.le]
      rw [show ((2 : ℕ) : ℝ) * ((E : ℝ)/2) = (E : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [← he]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by positivity)
  let B := b / 2^d * (N:ℝ)^d * (R:ℝ)^E
  have hp (n : ℕ) (hn : n ∈ Ico (R^2) (2*R^2)) : B ≤ ((configurationTuples Δ N n).card : ℝ) := by
    obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp hn
    have hcount := interior_card_mul_gram_le Δ hD hn₂ h2N
    have hr := hbnd n (hn₀.trans hn₁)
    have he : b*(R:ℝ)^E ≤ (gramRepresentationCount (anchoredRows Δ) n : ℝ) :=
      (mul_le_mul_of_nonneg_left (hpow n hn₁) hb.le).trans hr
    calc
      B = ((N:ℝ)/2)^d * (b*(R:ℝ)^E) := by dsimp [B]; rw [div_pow]; ring
      _ ≤ ((N-2*D*R:ℕ):ℝ)^d * (gramRepresentationCount (anchoredRows Δ) n : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hNsmall _) he (by positivity) (by positivity)
      _ ≤ _ := by exact_mod_cast hcount
  rw [weightedCount_one, le_div_iff₀ (sq_pos_of_pos hR')]
  change B * (R:ℝ)^2 ≤ _
  calc
    _ = ∑ _ ∈ Ico (R^2) (2*R^2), B := by
      simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [show 2*R^2-R^2 = R^2 by omega, Nat.cast_pow, mul_comm]
    _ ≤ _ := sum_le_sum hp

end
end LottTheorems.Simplex
