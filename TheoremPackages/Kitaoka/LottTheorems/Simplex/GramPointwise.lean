import LottTheorems.Simplex.DyadicWindow

/-! Recover the lower bound for each sufficiently large integral Gram scale
from the pointwise box estimate. The anchor is the only lost degree of freedom. -/
namespace LottTheorems.Simplex
open Filter

/-- Recording the first vertex and all displacements determines the tuple. -/
theorem configurationTuples_card_le_gram {k d : ℕ} (Δ : Fin (k+1) → Point d) (N n : ℕ) :
    (configurationTuples Δ N n).card ≤ N^d * gramRepresentationCount (anchoredRows Δ) n := by
  let X := ↑(box d N)
  let M := {m : Fin k → Point d // GramRepresentation (anchoredRows Δ) m n}
  have hm (z : ↑(configurationTuples Δ N n)) :
      GramRepresentation (anchoredRows Δ) (anchoredRows z.val) n := by
    have hz := (mem_configurationTuples.mp z.property).2
    apply (gramRepresentation_iff_edges _ _).mpr
    constructor
    · intro i
      simpa only [sqDist, sq, latticeDot, anchoredRows, Pi.sub_apply] using hz i.succ 0
    · intro i j
      simpa only [sqDist, sq, latticeDot, latticeDistanceSq, anchoredRows,
        sub_sub_sub_cancel_right, Pi.sub_apply] using hz i.succ j.succ
  let f (z : ↑(configurationTuples Δ N n)) : X × M :=
    (⟨z.val 0,(mem_configurationTuples.mp z.property).1 0⟩, ⟨anchoredRows z.val,hm z⟩)
  have hf : Function.Injective f := by
    intro x y h
    have hzero : x.val 0 = y.val 0 := congrArg (fun p : X × M => p.1.val) h
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero => exact hzero
    | succ j =>
      have he : x.val j.succ - x.val 0 = y.val j.succ - y.val 0 :=
        congrArg (fun p : X × M => p.2.val j) h
      rw [hzero] at he
      simpa using he
  simpa only [X, M, Nat.card_prod, Nat.card_eq_finsetCard, card_box, gramRepresentationCount]
    using Nat.card_le_card_of_injective f hf

/-- The ceiling of the preferred real box side rounds the scaled parameter
down by at most the tolerance, once the scale is sufficiently large. -/
private theorem box_side_for_gram {s a : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (ha : 0 < a)
    (N₀ : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ N : ℕ, N₀ ≤ N ∧ 0 < (N:ℝ) ∧
      (n:ℝ) ≤ (N:ℝ)^2 ∧ |(n:ℝ)/(N:ℝ)^2 - s| ≤ a := by
  let L := max N₀ (⌈2/a⌉₊ + 1)
  refine ⟨L^2,?_⟩
  intro n hn
  let x := Real.sqrt ((n:ℝ)/s)
  let N := ⌈x⌉₊
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x^2 = (n:ℝ)/s := Real.sq_sqrt (by positivity)
  have hn' : (n:ℝ) ≤ (N:ℝ)^2 * s := by
    rw [← div_le_iff₀ hs, ← hx2]
    exact pow_le_pow_left₀ hx (Nat.le_ceil _) 2
  have hnN := hn'.trans (mul_le_of_le_one_right (sq_nonneg _) hs')
  have hLN : L ≤ N := by
    have h : L^2 ≤ N^2 := hn.trans (by exact_mod_cast hnN)
    nlinarith
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hLN
  have hle : ⌈2/a⌉₊ + 1 ≤ N := (le_max_right _ _).trans hLN
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN' : 0 < (N:ℝ) := by linarith
  have ht : 2/a ≤ (N:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (show ⌈2/a⌉₊ ≤ N by omega))
  have ht' := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp ht) hN'.le
  have hu : (N:ℝ) - 1 ≤ x := by
    have h : (N:ℝ) < x + 1 := Nat.ceil_lt_add_one hx
    linarith
  have hl : ((N:ℝ) - 1)^2 * s ≤ n := by
    rw [← le_div_iff₀ hs, ← hx2]
    exact pow_le_pow_left₀ (by linarith) hu 2
  refine ⟨N,hN₀,hN',hnN,?_⟩
  have hupper : (n:ℝ)/(N:ℝ)^2 ≤ s :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hupper), neg_sub, sub_le_comm, le_div_iff₀ (by positivity)]
  linarith only [ht', hl, hs, mul_le_mul_of_nonneg_right hs' hN'.le]

/-- Pointwise counts at one interior ratio give the Gram lower bound at all
sufficiently large integer scales, with no arithmetic input left to assume. -/
theorem kitaokaLowerBound_of_interior {k d : ℕ} {Δ : Fin (k+1) → Point d}
    (hd : k+1 ≤ d) (h : InteriorCounts Δ) : KitaokaLowerBound Δ := by
  obtain ⟨B,hB,a,c,ha,hc,hcount⟩ := h
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hcount
  let s := (3:ℝ)/(2*(B:ℝ)^2)
  have hB' : 2 ≤ (B:ℝ) := by exact_mod_cast (show 2 ≤ B by omega)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : s ≤ 1 := by
    dsimp [s]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨n₀,hscale⟩ := box_side_for_gram hs hs' ha N₀
  refine ⟨c,hc,n₀,?_⟩
  intro n hn
  obtain ⟨N,hN,hpos,hnN,hnear⟩ := hscale n hn
  let E := k*(d-(k+1))
  have hp : (n:ℝ)^((E:ℝ)/2) ≤ (N:ℝ)^E := by
    calc
      _ ≤ ((N:ℝ)^2)^((E:ℝ)/2) :=
        Real.rpow_le_rpow (by positivity) hnN (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast_mul hpos.le]
        rw [show ((2 : ℕ) : ℝ) * ((E : ℝ)/2) = (E : ℝ) by push_cast; ring,
          Real.rpow_natCast]
  have hbox := hN₀ N hN n hnear
  rw [countExponent, simplex_box_exponent _ _ hd, pow_add] at hbox
  apply le_of_mul_le_mul_left _ (pow_pos hpos d)
  calc
    _ ≤ (N:ℝ)^d * (c * (N:ℝ)^E) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hc.le) (by positivity)
    _ = c * ((N:ℝ)^d * (N:ℝ)^E) := by ring
    _ ≤ ((configurationTuples Δ N n).card:ℝ) := hbox
    _ ≤ _ := by exact_mod_cast configurationTuples_card_le_gram Δ N n

end LottTheorems.Simplex
