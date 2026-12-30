import LottTheorems.Simplex.DirectFrame

/-!
Each array of entries in [0,M) gives a different image lattice after adding
4(n+1)² M times the identity. If two lattices agreed, subtracting matched
columns would give a nonzero lattice vector shorter than the expansion bound.
-/
namespace LottTheorems.Simplex
open SimplexDensity.LatticeGeometry Finset
noncomputable section
namespace DirectFrame
variable {n M : ℕ}

abbrev Code (n M : ℕ) := Fin n → Fin n → Fin M

def col (i : Code n M) (j : Fin n) : Fin n → ℤ := fun k => (i j k).val

def perturb (i : Code n M) : Ambient n →ₗ[ℝ] Ambient n where
  toFun x := ∑ j, x j • integerEmbedding n (col i j)
  map_add' x y := by simp only [PiLp.add_apply,add_smul,sum_add_distrib]
  map_smul' a x := by simp only [PiLp.smul_apply,smul_eq_mul,mul_smul,smul_sum,RingHom.id_apply]

def shift (n M : ℕ) : ℤ := 4*((n:ℤ)+1)^2*M

def matrix (i : Code n M) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) where
  toFun x := shift n M • x + ∑ j, x j • col i j
  map_add' x y := by
    simp only [Pi.add_apply,add_smul,sum_add_distrib,smul_add]
    abel
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,smul_sum,RingHom.id_apply,smul_add]
    rw [smul_comm (shift n M) a]

def linear (i : Code n M) : Ambient n →ₗ[ℝ] Ambient n :=
  ((shift n M : ℤ):ℝ) • LinearMap.id + perturb i

theorem embeds (i : Code n M) (x : Fin n → ℤ) :
    integerEmbedding n (matrix i x) = linear i (integerEmbedding n x) := by
  change integerEmbedding n (shift n M • x + ∑ j, x j • col i j) =
    ((shift n M : ℤ) : ℝ) • integerEmbedding n x + ∑ j, integerEmbedding n x j • integerEmbedding n (col i j)
  simp only [map_add,map_sum,map_smul,integerEmbedding_apply,Int.cast_smul_eq_zsmul]

def size (n M : ℕ) := ((n:ℝ)+1)^2 * M

theorem size_lower (n M : ℕ) : (M:ℝ) ≤ size n M :=
  le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by simp))

theorem col_le (i : Code n M) (j : Fin n) :
    ‖integerEmbedding n (col i j)‖ ≤ ((n:ℝ)+1)*M := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _k : Fin n, (M:ℝ)^2 := by
      apply sum_le_sum
      intro k _
      simp only [integerEmbedding_apply,col,Int.cast_natCast]
      exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (i j k).isLt.le) _
    _ = (n:ℝ) * (M:ℝ)^2 := by simp
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (sq_nonneg _)

theorem perturb_le (i : Code n M) (x : Ambient n) : ‖perturb i x‖ ≤ size n M * ‖x‖ := by
  change ‖∑ j, x j • integerEmbedding n (col i j)‖ ≤ _
  calc
    _ ≤ ∑ _j : Fin n, ‖x‖ * (((n:ℝ)+1)*M) := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro j _
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le x j) (col_le i j) (norm_nonneg _) (norm_nonneg _)
    _ = (n:ℝ) * (‖x‖ * (((n:ℝ)+1)*M)) := by simp
    _ ≤ ((n:ℝ)+1) * (‖x‖ * (((n:ℝ)+1)*M)) := by gcongr; linarith
    _ = _ := by unfold size; ring

theorem shift_norm (x : Ambient n) :
    ‖((shift n M : ℤ) : ℝ) • x‖ = 4 * size n M * ‖x‖ := by
  rw [norm_smul,Real.norm_eq_abs]
  unfold shift size
  push_cast
  rw [abs_of_nonneg (by positivity)]
  ring

theorem lower (i : Code n M) (x : Ambient n) :
    3 * size n M * ‖x‖ ≤ ‖linear i x‖ := by
  change _ ≤ ‖((shift n M : ℤ):ℝ) • x + perturb i x‖
  have h := norm_sub_le (((shift n M : ℤ):ℝ) • x + perturb i x) (perturb i x)
  rw [add_sub_cancel_right,shift_norm] at h
  linarith [perturb_le i x]

theorem upper (i : Code n M) (x : Ambient n) :
    ‖linear i x‖ ≤ (directFrameConstant n * M)*‖x‖ := by
  change ‖((shift n M : ℤ):ℝ) • x + perturb i x‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [shift_norm]
  have h := perturb_le i x
  unfold directFrameConstant
  unfold size at *
  linarith

def ofCode (i : Code n M) : DirectFrame n M where
  z := matrix i
  g := linear i
  hz := embeds i
  lo x := (mul_le_mul_of_nonneg_right
    (by linarith [size_lower n M,Nat.cast_nonneg (α := ℝ) M]) (norm_nonneg _)).trans (lower i x)
  hi := upper i

theorem column (i : Code n M) (j : Fin n) :
    matrix i (Pi.single j 1) = shift n M • (Pi.single j 1 : Fin n → ℤ) + col i j := by
  simp [matrix,Pi.single_apply]

theorem matching {i k : Code n M} (hm : 1 ≤ M) (j : Fin n) {y : Fin n → ℤ}
    (hy : matrix k y = matrix i (Pi.single j 1)) : y = Pi.single j 1 := by
  let v := y - (Pi.single j 1 : Fin n → ℤ)
  have he : linear k (integerEmbedding n v) =
      integerEmbedding n (col i j) - integerEmbedding n (col k j) := by
    rw [← embeds]
    unfold v
    rw [map_sub,hy,column,column,add_sub_add_left_eq_sub,map_sub]
  have h := lower k (integerEmbedding n v)
  rw [he] at h
  have hb (a : Code n M) : ‖integerEmbedding n (col a j)‖ ≤ size n M :=
    (col_le a j).trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by simp) (by norm_num)) (Nat.cast_nonneg _))
  have hs : 0 < size n M := lt_of_lt_of_le (by positivity) (size_lower n M)
  have hv : ‖integerEmbedding n v‖ < 1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 3 * size n M)
    linarith [(norm_sub_le _ _).trans (add_le_add (hb i) (hb k))]
  exact sub_eq_zero.mp (integer_norm_lt_one _ hv)

theorem distinct (hm : 1 ≤ M) {i k : Code n M}
    (h : (⊤ : DirectLattice n).map (matrix i) = (⊤ : DirectLattice n).map (matrix k)) :
    i = k := by
  funext j t
  have hm' : matrix i (Pi.single j 1) ∈ (⊤ : DirectLattice n).map (matrix k) := by
    rw [← h]
    exact ⟨_,Submodule.mem_top,rfl⟩
  obtain ⟨y,_,hy⟩ := hm'
  rw [matching hm j hy,column,column] at hy
  have hc := congrFun (add_left_cancel hy) t
  apply Fin.ext
  exact_mod_cast (show ((i j t).val : ℤ) = (k j t).val from hc.symm)

end DirectFrame

theorem direct_frames (n M : ℕ) (hm : 1 ≤ M) :
    ∃ A : (Fin n → Fin n → Fin M) → DirectFrame n M,
      Function.Injective (fun i => (⊤ : DirectLattice n).map (A i).z) :=
  ⟨DirectFrame.ofCode, fun _ _ h => DirectFrame.distinct hm h⟩

end
end LottTheorems.Simplex
