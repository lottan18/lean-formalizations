import LottTheorems.Simplex.KimDiagonal

/-! # The shared sign and the radial parameter

On the determinant-one locus the two determinants are never zero.
Their common sign is therefore locally constant. The real parameter
t = log |det D| gives a global chart on either component. -/
noncomputable section
open Matrix SimplexDensity.UnimodularSpace Topology Filter
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ}

theorem diagonal_first_ne (x : Diag r s) : x.val.1.det ≠ 0 :=
  left_ne_zero_of_mul (by rw [x.property]; exact one_ne_zero)

theorem diagonal_second_ne (x : Diag r s) : x.val.2.det ≠ 0 :=
  right_ne_zero_of_mul (by rw [x.property]; exact one_ne_zero)

def diagonalSign (x : Diag r s) : Bool := decide (x.val.2.det < 0)
def diagonalTime (x : Diag r s) := Real.log |x.val.2.det|

theorem diagonalSign_continuous (r s : ℕ) :
    Continuous (diagonalSign (r:=r) (s:=s)) := by
  have h : Continuous fun x : Diag r s => x.val.2.det := continuous_subtype_val.snd.matrix_det
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases lt_or_gt_of_ne (diagonal_second_ne x) with hn|hp
  · apply (continuousAt_const (y:=true)).congr
    filter_upwards [h.continuousAt.eventually (gt_mem_nhds hn)] with y hy
    simp [diagonalSign,show y.val.2.det < 0 from hy]
  · apply (continuousAt_const (y:=false)).congr
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    simp [diagonalSign,not_lt.mpr (show 0 < y.val.2.det from hy).le]

theorem diagonalTime_continuous (r s : ℕ) : Continuous (diagonalTime (r:=r) (s:=s)) := by
  have h : Continuous fun x : Diag r s => x.val.2.det := continuous_subtype_val.snd.matrix_det
  exact h.abs.log fun x => abs_ne_zero.mpr (diagonal_second_ne x)

theorem diagonal_det_second (x : Diag r s) :
    x.val.2.det = Real.exp (diagonalTime x) * determinantSign (diagonalSign x) := by
  rw [diagonalTime,Real.exp_log (abs_pos.mpr (diagonal_second_ne x))]
  rcases lt_or_ge x.val.2.det 0 with h|h
  · simp [determinantSign,diagonalSign,h,abs_of_neg h]
  · simp [determinantSign,diagonalSign,not_lt.mpr h,abs_of_nonneg h]

theorem diagonal_det_first (x : Diag r s) :
    x.val.1.det = Real.exp (-diagonalTime x) * determinantSign (diagonalSign x) := by
  apply mul_right_cancel₀ (diagonal_second_ne x)
  rw [x.property,diagonal_det_second x,mul_mul_mul_comm,determinantSign_mul_self,
    mul_one,← Real.exp_add,neg_add_cancel,Real.exp_zero]

def diagonalInverse (hr : 0 < r) (hs : 0 < s) (x : Diag r s) : DiagCoords r s :=
  (diagonalSign x,diagonalTime x,
    normalizeFrame hr _ _ _ (diagonal_det_first x),
    normalizeFrame hs _ _ _ (diagonal_det_second x))

theorem diagonalInverse_continuous (hr : 0 < r) (hs : 0 < s) :
    Continuous (diagonalInverse hr hs) := by
  have hsign := diagonalSign_continuous r s
  have ht := diagonalTime_continuous r s
  apply Continuous.prodMk hsign
  apply Continuous.prodMk ht
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact signedPart_continuous hsign ht.neg.neg continuous_subtype_val.fst
  · apply Continuous.subtype_mk
    exact signedPart_continuous hsign ht.neg continuous_subtype_val.snd

@[simp] theorem diagonalSign_pair (hr : 0 < r) (hs : 0 < s) (y : DiagCoords r s) :
    diagonalSign (diagonalPair hr hs y) = y.1 := by
  change decide ((signedFrame y.1 y.2.1 y.2.2.2).det < 0) = _
  rw [signedFrame_det hs]
  cases h : y.1 <;> simp [determinantSign,Real.exp_pos,not_lt.mpr (Real.exp_pos _).le]

@[simp] theorem diagonalTime_pair (hr : 0 < r) (hs : 0 < s) (y : DiagCoords r s) :
    diagonalTime (diagonalPair hr hs y) = y.2.1 := by
  change Real.log |(signedFrame y.1 y.2.1 y.2.2.2).det| = _
  rw [signedFrame_det hs,abs_mul,abs_determinantSign,mul_one,abs_of_pos (Real.exp_pos _),
    Real.log_exp]

theorem diagonalInverse_pair (hr : 0 < r) (hs : 0 < s) (y : DiagCoords r s) :
    diagonalInverse hr hs (diagonalPair hr hs y) = y := by
  let x := diagonalPair hr hs y
  refine Prod.ext (diagonalSign_pair hr hs y) (Prod.ext (diagonalTime_pair hr hs y) (Prod.ext ?_ ?_))
  · apply Subtype.ext
    change signedPart (diagonalSign x) (- -diagonalTime x) x.val.1 = y.2.2.1.val
    rw [show diagonalSign x = y.1 from diagonalSign_pair hr hs y,
      show diagonalTime x = y.2.1 from diagonalTime_pair hr hs y]
    exact signedPart_inverse _ _ _
  · apply Subtype.ext
    change signedPart (diagonalSign x) (-diagonalTime x) x.val.2 = y.2.2.2.val
    rw [show diagonalSign x = y.1 from diagonalSign_pair hr hs y,
      show diagonalTime x = y.2.1 from diagonalTime_pair hr hs y]
    exact signedPart_inverse _ _ _

theorem diagonalPair_inverse (hr : 0 < r) (hs : 0 < s) (x : Diag r s) :
    diagonalPair hr hs (diagonalInverse hr hs x) = x := by
  apply Subtype.ext
  apply Prod.ext
  · exact signedFrame_normalize hr _ _ _ (diagonal_det_first x)
  · exact signedFrame_normalize hs _ _ _ (diagonal_det_second x)

def diagonalChart (hr : 0 < r) (hs : 0 < s) : DiagCoords r s ≃ₜ Diag r s where
  toFun := diagonalPair hr hs
  invFun := diagonalInverse hr hs
  left_inv := diagonalInverse_pair hr hs
  right_inv := diagonalPair_inverse hr hs
  continuous_toFun := diagonalPair_continuous hr hs
  continuous_invFun := diagonalInverse_continuous hr hs

end LottTheorems.Simplex.Kim
