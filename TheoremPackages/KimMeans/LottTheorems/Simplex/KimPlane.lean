import LottTheorems.Simplex.KimUpper

/-! The coordinate plane and the vanishing lower left block. -/
open Matrix SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ}

def plane (r s : ℕ) : Submodule ℝ (Ambient (r+s)) where
  carrier := {x | ∀ j : Fin s, x (Fin.natAdd r j) = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro x y hx hy j
    change x (Fin.natAdd r j) + y (Fin.natAdd r j) = 0
    rw [hx j,hy j,zero_add]
  smul_mem' := by
    intro a x hx j
    change a * x (Fin.natAdd r j) = 0
    rw [hx j,mul_zero]

theorem plane_iff (g : RealSL (r+s)) :
    g ∈ parabolic (plane r s) ↔ (splitMat r s g.val).toBlocks₂₁ = 0 := by
  constructor
  · intro hg
    ext j i
    let v : Ambient (r+s) := WithLp.toLp 2 (Pi.single (Fin.castAdd s i) (1:ℝ))
    have hv : v ∈ plane r s := by
      intro t
      have hn : Fin.natAdd r t ≠ Fin.castAdd s i := by
        intro h
        have ha := congrArg Fin.val h
        simp only [Fin.val_natAdd,Fin.val_castAdd] at ha
        omega
      exact Pi.single_eq_of_ne hn _
    have hh := hg v hv j
    change (∑ a, g (Fin.natAdd r j) a * (Pi.single (Fin.castAdd s i) (1:ℝ) : Fin (r+s) → ℝ) a) = 0 at hh
    change g (Fin.natAdd r j) (Fin.castAdd s i) = 0
    simpa [Pi.single_apply] using hh
  · intro hg x hx j
    have hz (i : Fin r) : g (Fin.natAdd r j) (Fin.castAdd s i) = 0 :=
      congrFun (congrFun hg j) i
    rw [frame_apply, Fin.sum_univ_add]
    simp [hz, show ∀ k : Fin s, x (Fin.natAdd r k) = 0 from hx]

abbrev P (r s : ℕ) := parabolic (plane r s)

def block (A : Sq r ℝ) (B : Rect r s ℝ) (D : Sq s ℝ)
    (h : A.det * D.det = 1) : P r s :=
  ⟨⟨upper A B D, (upper_det _ _ _).trans h⟩, (plane_iff _).mpr (by
    change (splitMat r s (upper A B D)).toBlocks₂₁ = 0
    rw [split_upper, toBlocks_fromBlocks₂₁])⟩

def tl (p : P r s) := (splitMat r s p.val.val).toBlocks₁₁
def tr (p : P r s) := (splitMat r s p.val.val).toBlocks₁₂
def br (p : P r s) := (splitMat r s p.val.val).toBlocks₂₂

theorem upper_recover (p : P r s) : upper (tl p) (tr p) (br p) = p.val.val :=
  upper_split _ ((plane_iff _).mp p.property)

theorem block_det (p : P r s) : (tl p).det * (br p).det = 1 := by
  rw [← upper_det _ (tr p), upper_recover]
  exact p.val.property

theorem block_ext {p q : P r s} (ha : tl p = tl q) (hb : tr p = tr q) (hd : br p = br q) :
    p = q := by
  apply Subtype.ext
  apply Subtype.ext
  rw [← upper_recover p, ← upper_recover q,ha,hb,hd]

end LottTheorems.Simplex.Kim
end
