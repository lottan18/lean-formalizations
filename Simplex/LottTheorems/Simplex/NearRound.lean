import LottTheorems.Simplex.NearData
import LottTheorems.Simplex.SingularBound

/-! Rounding a real configuration into prescribed congruence classes in
the integral box, and the resulting error in its squared distances. -/
namespace LottTheorems.Simplex
noncomputable section
open Finset
namespace NearGrid
variable {K d N m n : ℕ} {a δ r : ℝ}

def InCube (x : RealVertices K d) : Prop := ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1

theorem realDistances_lipschitz {x y : RealVertices K d} (hx : InCube x) (hy : InCube y)
    (hxy : ‖x-y‖ ≤ r) (e : SimplexEdge K) :
    |realDistances x e - realDistances y e| ≤ 4*d*r := by
  have hd (i : Fin K) (j : Fin d) : |x i j - y i j| ≤ r := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm ((x-y) i) j).trans ((norm_le_pi_norm (x-y) i).trans hxy)
  unfold realDistances
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ ((2:ℝ)*r*2) ?_).trans_eq
  · simp only [card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  intro j _
  let i := e.val.1
  let l := e.val.2
  have h1 : |x i j - x l j - (y i j - y l j)| ≤ 2*r := by
    have hi := abs_le.mp (hd i j)
    have hl := abs_le.mp (hd l j)
    apply abs_le.mpr
    constructor <;> linarith
  have h2 : |x i j - x l j + (y i j - y l j)| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> linarith [hx i j,hx l j,hy i j,hy l j]
  rw [sq_sub_sq,abs_mul,mul_comm]
  exact mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans hxy))

def rounded (N : ℕ) (z : ZMod m) (x : ℝ) : ℤ :=
  (z.val:ℤ) + (m:ℤ)*⌊((N:ℝ)*x - z.val)/m⌋

theorem rounded_mod [NeZero m] (z : ZMod m) (x : ℝ) : (rounded N z x : ZMod m) = z := by
  simp [rounded]

theorem rounded_bounds [NeZero m] (z : ZMod m) (x : ℝ) :
    (N:ℝ)*x - m < rounded N z x ∧ (rounded N z x:ℝ) ≤ (N:ℝ)*x := by
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h₁ := (le_div_iff₀ hm).mp (Int.floor_le (((N:ℝ)*x-z.val)/m))
  have h₂ := (div_lt_iff₀ hm).mp (Int.lt_floor_add_one (((N:ℝ)*x-z.val)/m))
  unfold rounded
  push_cast
  constructor <;> linarith

def roundVertices (N : ℕ) (z : Fin K → Fin d → ZMod m) (x : RealVertices K d) :
    Fin K → Point d := fun i j => rounded N (z i j) (x i j)

def rescale (N : ℕ) (u : Fin K → Point d) : RealVertices K d :=
  fun i j => (u i j:ℝ)/N

theorem roundVertices_box [NeZero m] (hN : 0 < N) (hstep : (m:ℝ)/N ≤ a)
    (z : Fin K → Fin d → ZMod m) {x : RealVertices K d}
    (hx : ∀ i j, a ≤ x i j ∧ x i j ≤ 1-a) :
    ∀ i, roundVertices N z x i ∈ box d N := by
  have hNr : (0:ℝ) < N := by positivity
  have ha : 0 ≤ a := (by positivity : 0 ≤ (m:ℝ)/N).trans hstep
  intro i
  rw [mem_box]
  intro j
  obtain ⟨h₁,h₂⟩ := rounded_bounds (N:=N) (z i j) (x i j)
  have hlow := (div_le_iff₀ hNr).mp (hstep.trans (hx i j).1)
  have hup := mul_le_mul_of_nonneg_left
    (show x i j ≤ 1 by linarith [(hx i j).2]) hNr.le
  constructor
  · change (0:ℤ)+1 ≤ rounded N (z i j) (x i j)
    apply Int.add_one_le_of_lt
    exact_mod_cast (show (0:ℝ) < rounded N (z i j) (x i j) by linarith)
  · exact_mod_cast (show (rounded N (z i j) (x i j):ℝ) ≤ N by linarith)

theorem roundVertices_error [NeZero m] (hN : 0 < N) (z : Fin K → Fin d → ZMod m)
    (x : RealVertices K d) :
    ‖rescale N (roundVertices N z x) - x‖ ≤ (m:ℝ)/N := by
  have hNr : (0:ℝ) < N := by positivity
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  simp only [Pi.sub_apply,rescale,roundVertices,Real.norm_eq_abs]
  obtain ⟨h₁,h₂⟩ := rounded_bounds (N:=N) (z i j) (x i j)
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith


theorem rescale_inCube (hN : 0 < N) {u : Fin K → Point d} (hu : ∀ i, u i ∈ box d N) :
    InCube (rescale N u) := by
  intro i j
  obtain ⟨h₁,h₂⟩ := mem_box.mp (hu i) j
  have h₀ : (0:ℝ) ≤ u i j := by exact_mod_cast (show (0:ℤ) ≤ u i j by omega)
  exact ⟨div_nonneg h₀ (by positivity), (div_le_one (by positivity : (0:ℝ) < N)).mpr
    (by exact_mod_cast h₂)⟩

theorem rescale_target_error (hN : 0 < N) (Δ u : Fin K → Point d) (n : ℕ)
    (e : SimplexEdge K) :
    (((edgeDistance u - scaledTarget Δ n) e):ℝ) =
      (realDistances (rescale N u) e - realTarget Δ ((n:ℝ)/N^2) e)*(N:ℝ)^2 := by
  have he : realDistances (rescale N u) e * (N:ℝ)^2 = (edgeDistance u e : ℝ) := by
    unfold realDistances edgeDistance sqDist
    rw [sum_mul,Int.cast_sum]
    refine sum_congr rfl (fun j _ => ?_)
    unfold rescale
    push_cast
    field_simp
  rw [sub_mul,he,Pi.sub_apply,scaledTarget,realTarget]
  push_cast
  field_simp

theorem interior_inCube (ha : 0 ≤ a) {x : RealVertices K d}
    (hx : ∀ i j, a ≤ x i j ∧ x i j ≤ 1-a) : InCube x :=
  fun i j => ⟨ha.trans (hx i j).1, (hx i j).2.trans (sub_le_self _ ha)⟩

theorem roundVertices_near [NeZero m] {Δ : Fin K → Point d} (hN : 0 < N)
    (hstep : (m:ℝ)/N ≤ a) (herr : 4*d*((m:ℝ)/N) ≤ δ/2)
    {z : Fin K → Fin d → ZMod m} (hz : residueEdgeEquations Δ m n z)
    {x : RealVertices K d} (hx : ∀ i j, a ≤ x i j ∧ x i j ≤ 1-a)
    {v : SimplexEdge K → ℝ} (hv : ‖v‖ ≤ δ/2)
    (he : realDistances x = realTarget Δ ((n:ℝ)/N^2) + v) :
    roundVertices N z x ∈ nearTuples N m δ (scaledTarget Δ n) := by
  classical
  have hb := roundVertices_box hN hstep z hx
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hb, ?_⟩
  intro e
  constructor
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Pi.sub_apply,Int.cast_sub,sub_eq_zero]
    simp only [edgeDistance,sqDist,roundVertices,Int.cast_sum,Int.cast_pow,Int.cast_sub,
      rounded_mod,scaledTarget,Int.cast_mul,Int.cast_natCast]
    simpa only [edgeDistance,sqDist,Int.cast_sum,Int.cast_pow,Int.cast_sub] using hz e
  · have hcube := interior_inCube ((by positivity : 0 ≤ (m:ℝ)/N).trans hstep) hx
    have h := realDistances_lipschitz (rescale_inCube hN hb) hcube (roundVertices_error hN z x) e
    have hv' : |v e| ≤ δ/2 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm v e).trans hv
    rw [he,Pi.add_apply] at h
    rw [rescale_target_error hN,abs_mul,abs_of_nonneg (sq_nonneg (N:ℝ))]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp h,abs_le.mp hv']

end NearGrid
end
end LottTheorems.Simplex

