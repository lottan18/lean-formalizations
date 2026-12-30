import LottTheorems.Simplex.NearRound

/-! A mesh in the real chart survives rounding. The distance variables and
the complementary linear coordinates are separated on the scale m/N. -/
namespace LottTheorems.Simplex
noncomputable section
open Finset
namespace NearGrid
variable {K d N m n : ℕ} {a δ r μ : ℝ} {ι : Type}

abbrev Mesh (ι : Type) (a μ : ℝ) := ι → Fin (⌊a/μ⌋₊+1)

def meshPoint (u : Mesh ι a μ) (i : ι) : ℝ := (u i).val * μ

theorem meshPoint_norm [Fintype ι] (ha : 0 ≤ a) (hμ : 0 < μ) (u : Mesh ι a μ) :
    ‖meshPoint u‖ ≤ a := by
  apply (pi_norm_le_iff_of_nonneg ha).mpr
  intro i
  unfold meshPoint
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (le_div_iff₀ hμ).mp
  apply le_trans _ (Nat.floor_le (div_nonneg ha hμ.le))
  exact_mod_cast Nat.le_of_lt_succ (u i).isLt

theorem meshPoint_unique {u v : Mesh ι a μ} (hμ : 0 < μ)
    (h : ∀ i, |meshPoint u i - meshPoint v i| < μ) : u = v := by
  funext i
  apply Fin.ext
  have he := abs_lt.mp (h i)
  unfold meshPoint at he
  rcases lt_trichotomy (u i).val (v i).val with hl | hl | hl
  · have hle : ((u i).val:ℝ) + 1 ≤ (v i).val := by exact_mod_cast hl
    linarith [mul_le_mul_of_nonneg_right hle hμ.le]
  · exact hl
  · have hle : ((v i).val:ℝ) + 1 ≤ (u i).val := by exact_mod_cast hl
    linarith [mul_le_mul_of_nonneg_right hle hμ.le]

def spacing (P : RealVertices K d →L[ℝ] FreeCoordinates K d) : ℝ :=
  8*d + 2*‖P‖ + 1

theorem spacing_pos (P : RealVertices K d →L[ℝ] FreeCoordinates K d) : 0 < spacing P := by
  unfold spacing
  positivity

abbrev Parameters (K d : ℕ) (δ a μ : ℝ) :=
  Mesh (SimplexEdge K) (δ/2) μ × Mesh (Fin (K*d - K.choose 2)) a μ

theorem params_eq (P : RealVertices K d →L[ℝ] FreeCoordinates K d)
    (hr : 0 < r) (hμ : μ = spacing P * r)
    {p q : Parameters K d δ a μ} {x x' : RealVertices K d}
    (hx : InCube x) (hx' : InCube x') (hxx : ‖x-x'‖ ≤ 2*r)
    {u : SimplexEdge K → ℝ} {y : FreeCoordinates K d}
    (he : realDistances x = u + meshPoint p.1)
    (he' : realDistances x' = u + meshPoint q.1)
    (hw : P x = y + meshPoint p.2)
    (hw' : P x' = y + meshPoint q.2) : p = q := by
  have hμ' : 0 < μ := hμ.symm ▸ mul_pos (spacing_pos P) hr
  apply Prod.ext
  · apply meshPoint_unique hμ'
    intro i
    have h := realDistances_lipschitz hx hx' hxx i
    rw [he,he',Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub] at h
    apply h.trans_lt
    rw [hμ,spacing]
    linarith [mul_nonneg (norm_nonneg P) hr.le]
  · apply meshPoint_unique hμ'
    intro i
    have h := (P.le_opNorm (x-x')).trans (mul_le_mul_of_nonneg_left hxx (norm_nonneg P))
    rw [map_sub,hw,hw',add_sub_add_left_eq_sub] at h
    rw [← Real.norm_eq_abs]
    apply ((norm_le_pi_norm (meshPoint p.2-meshPoint q.2) i).trans h).trans_lt
    rw [hμ,spacing]
    linarith [show 0 ≤ (d:ℝ)*r by positivity]

theorem roundVertices_inj [NeZero m] (hN : 0 < N)
    {z z' : Fin K → Fin d → ZMod m} {x x' : RealVertices K d}
    (he : roundVertices N z x = roundVertices N z' x') :
    z = z' ∧ ‖x-x'‖ ≤ 2*((m:ℝ)/N) := by
  constructor
  · funext i j
    have hh := congrArg (Int.cast : ℤ → ZMod m) (congrFun (congrFun he i) j)
    simpa only [roundVertices,rounded_mod] using hh
  · have h := roundVertices_error hN z x
    rw [he,norm_sub_rev] at h
    apply (norm_sub_le_norm_sub_add_norm_sub x (rescale N (roundVertices N z' x')) x').trans
    rw [two_mul]
    exact add_le_add h (roundVertices_error hN z' x')

/-- Uniformly over all residues, the full product of the two meshes
injects into the integer tuples counted at this thickness. -/
theorem count_mesh [NeZero m] {Δ : Fin K → Point d}
    (P : RealVertices K d →L[ℝ] FreeCoordinates K d) (y : FreeCoordinates K d)
    (hδ : 0 < δ) (hδa : δ ≤ a)
    (hN : 0 < N) (hstep : (m:ℝ)/N ≤ a) (herr : 4*d*((m:ℝ)/N) ≤ δ/2)
    (hμ : μ = spacing P * ((m:ℝ)/N))
    (hc : ∀ v : SimplexEdge K → ℝ, ‖v‖ ≤ a →
      ∀ w : FreeCoordinates K d, ‖w‖ ≤ a →
      ∃ x : RealVertices K d, (∀ i j, a ≤ x i j ∧ x i j ≤ 1-a) ∧
        realDistances x = realTarget Δ ((n:ℝ)/N^2) + v ∧ P x = y + w) :
    residueEdgeCount Δ m n * Nat.card (Parameters K d δ a μ) ≤
      (nearTuples (d:=d) N m δ (scaledTarget Δ n)).card := by
  classical
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have ha := hδ.le.trans hδa
  have hμ' : 0 < μ := hμ.symm ▸ mul_pos (spacing_pos P) (by positivity)
  have hv (p : Parameters K d δ a μ) := meshPoint_norm (by positivity : 0 ≤ δ/2) hμ' p.1
  have hw (p : Parameters K d δ a μ) := meshPoint_norm ha hμ' p.2
  choose x hx he hf using fun p : Parameters K d δ a μ =>
    hc _ ((hv p).trans (by linarith)) _ (hw p)
  let A := {z // residueEdgeEquations Δ m n z} × Parameters K d δ a μ
  let F : A → ↥(nearTuples (d:=d) N m δ (scaledTarget Δ n)) :=
    fun u => ⟨roundVertices N u.1.val (x u.2),
      roundVertices_near hN hstep herr u.1.property (hx u.2) (hv u.2) (he u.2)⟩
  have hi : Function.Injective F := by
    rintro ⟨z,p⟩ ⟨z',q⟩ h
    have hr : roundVertices N z.val (x p) = roundVertices N z'.val (x q) :=
      congrArg Subtype.val h
    obtain ⟨hz,hx'⟩ := roundVertices_inj hN hr
    exact Prod.ext (Subtype.ext hz) (params_eq P (by positivity) hμ
      (interior_inCube ha (hx p)) (interior_inCube ha (hx q))
      hx' (he p) (he q) (hf p) (hf q))
  simpa only [A,Nat.card_prod,residueEdgeCount,Nat.card_eq_finsetCard] using
    Nat.card_le_card_of_injective F hi

end NearGrid
end
end LottTheorems.Simplex

