import LottTheorems.Simplex.LocalShift

/-! At a nonsingular integral target T the normalized counts stabilize
from level 2 vₚ(2 det T)+1 on. This includes every bad prime. -/
namespace LottTheorems.Simplex.LocalGram
noncomputable section
open Matrix Finset Filter Topology
variable {k d p t : ℕ}

def intTarget (Δ : Fin (k+1) → Point d) (n : ℕ) : Sym k ℤ :=
  (n:ℤ) • referenceGram Δ

def gramTarget (Δ : Fin (k+1) → Point d) (n m : ℕ) : Sym k (ZMod m) :=
  (Int.castRingHom (ZMod m)).mapMatrix (intTarget Δ n)

theorem gramTarget_apply (Δ : Fin (k+1) → Point d) (n m : ℕ) (i j : Fin k) :
    gramTarget Δ n m i j = (n:ZMod m) * (referenceGram Δ i j : ZMod m) := by
  change (((n:ℤ) * referenceGram Δ i j : ℤ) : ZMod m) = _
  rw [Int.cast_mul,Int.cast_natCast]

theorem gramTarget_symm (Δ : Fin (k+1) → Point d) (n m : ℕ) :
    (gramTarget Δ n m)ᵀ = gramTarget Δ n m := by
  ext i j
  change ((target Δ n j i : ℤ) : ZMod m) = ((target Δ n i j : ℤ) : ZMod m)
  rw [target_symm]

theorem gramTarget_proj (Δ : Fin (k+1) → Point d) (n p t : ℕ) :
    (proj p t).mapMatrix (gramTarget Δ n (p^(t+1))) = gramTarget Δ n (p^t) := by
  ext i j
  simp [gramTarget_apply]

theorem count_eq (Δ : Fin (k+1) → Point d) (n m : ℕ) :
    residueGramCount Δ m n =
      Nat.card {U : Rows k d (ZMod m) // gram U = gramTarget Δ n m} := by
  have he : residueGramEquations Δ m n = fun U => gram U = gramTarget Δ n m := by
    funext U
    apply propext
    constructor
    · intro h
      ext i j
      rw [gramTarget_apply]
      exact h i j
    · intro h i j
      rw [← gramTarget_apply, ← h]
      rfl
  rw [residueGramCount,he]

def discriminant (Δ : Fin (k+1) → Point d) (n : ℕ) : ℕ :=
  (2 * (intTarget Δ n).det).toNat

theorem disc_pos {Δ : Fin (k+1) → Point d} (hne : Nondegenerate Δ)
    {n : ℕ} (hn : 0 < n) : 0 < 2 * (intTarget Δ n).det := by
  have h : (0:ℝ) < (Int.castRingHom ℝ) (referenceGram Δ).det := by
    rw [RingHom.map_det]
    exact (referenceGram_posDef hne).det_pos
  have hp : 0 < (referenceGram Δ).det := by
    change (0:ℝ) < ((referenceGram Δ).det : ℝ) at h
    exact_mod_cast h
  rw [intTarget,det_smul]
  exact mul_pos (by decide) (mul_pos (pow_pos (by exact_mod_cast hn) _) hp)

theorem discriminant_pos {Δ : Fin (k+1) → Point d} (hne : Nondegenerate Δ)
    {n : ℕ} (hn : 0 < n) : 0 < discriminant Δ n :=
  by
    unfold discriminant
    have := disc_pos hne hn
    omega

theorem disc_cast {Δ : Fin (k+1) → Point d} (hne : Nondegenerate Δ)
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (discriminant Δ n : ZMod m) = 2 * (gramTarget Δ n m).det := by
  rw [gramTarget, ← RingHom.map_det]
  change _ = 2 * (((intTarget Δ n).det : ℤ) : ZMod m)
  rw [← Int.cast_ofNat (R:=ZMod m) 2, ← Int.cast_mul, ← Int.cast_natCast (discriminant Δ n)]
  rw [discriminant,Int.toNat_of_nonneg (disc_pos hne hn).le]

/-- Divide the last digit by the discriminant. The resulting scalar is
square-zero at this precision, exactly what the matrix shift uses. -/
theorem shift_scalar (hp : p.Prime) {D : ℕ} (hD : 0 < D)
    (ht : 2 * D.factorization p < t) :
    ∃ c : ZMod (p^(t+1)), c*c = 0 ∧ c * D = (p:ZMod (p^(t+1)))^t := by
  let a := D.factorization p
  let u := D / p^a
  have hcop : p.Coprime u := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hD.ne')
  have hu := (ZMod.isUnit_iff_coprime u (p^(t+1))).mpr (hcop.pow_left _).symm
  obtain ⟨r,hr⟩ := hu.exists_right_inv
  have ha : 2*a < t := ht
  have hzero : (p:ZMod (p^(t+1)))^(t-a+(t-a)) = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p (by omega)
  have he : (D:ZMod (p^(t+1))) = (p:ZMod (p^(t+1)))^a * (u:ZMod (p^(t+1))) := by
    rw [← Nat.cast_pow,← Nat.cast_mul,show p^a*u = D from Nat.ordProj_mul_ordCompl_eq_self _ _]
  refine ⟨(p:ZMod (p^(t+1)))^(t-a) * r, ?_, ?_⟩
  · rw [mul_mul_mul_comm,← pow_add,hzero,zero_mul]
  · rw [he,mul_mul_mul_comm,mul_comm r,hr,mul_one,← pow_add,Nat.sub_add_cancel (by omega)]

theorem count_stable {Δ : Fin (k+1) → Point d} (hne : Nondegenerate Δ)
    {n : ℕ} (hn : 0 < n) (hp : p.Prime) (ht : 2 * (discriminant Δ n).factorization p < t) :
    residueGramCount Δ (p^t) n * p^(d*k) =
    residueGramCount Δ (p^(t+1)) n * p^(Nat.card (Upper k)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨c,hc,he⟩ := shift_scalar hp (discriminant_pos hne hn) ht
  rw [disc_cast hne hn,← mul_assoc,mul_comm c] at he
  have h := (near_card (gramTarget Δ n (p^(t+1))) d).symm.trans
    (near_card_shift _ d (gramTarget_symm Δ n _) hc he)
  rw [gramTarget_proj,← count_eq,← count_eq] at h
  exact h

theorem normalized_stable {Δ : Fin (k+1) → Point d} (hne : Nondegenerate Δ)
    {n : ℕ} (hn : 0 < n) (q : Nat.Primes)
    (ht : 2 * (discriminant Δ n).factorization q.val < t) :
    normalizedGramCount Δ n q (t+1) = normalizedGramCount Δ n q t := by
  have : NeZero q.val := ⟨q.property.ne_zero⟩
  have he : (residueGramCount Δ (q.val^t) n : ℝ) * (q.val:ℝ)^(d*k) =
      (residueGramCount Δ (q.val^(t+1)) n : ℝ) * (q.val:ℝ)^(Nat.card (Upper k)) := by
    exact_mod_cast count_stable hne hn q.property ht
  change factor k d q.val (t+1) * (residueGramCount Δ (q.val^(t+1)) n:ℝ) =
      factor k d q.val t * (residueGramCount Δ (q.val^t) n:ℝ)
  have hp : 0 < (q.val : ℝ) := by exact_mod_cast q.property.pos
  apply mul_right_cancel₀ (pow_pos hp (d*k)).ne'
  rw [mul_assoc,mul_assoc,he,mul_left_comm,mul_left_comm (factor k d q.val t),factor_step]

def stableLevel (Δ : Fin (k+1) → Point d) (n : ℕ) (q : Nat.Primes) :=
  2*(discriminant Δ n).factorization q.val + 1

def localFactor (Δ : Fin (k+1) → Point d) (n : ℕ) (q : Nat.Primes) : ℝ :=
  normalizedGramCount Δ n q (stableLevel Δ n q)

/-- The full local limit, even at primes dividing the discriminant. -/
theorem levelLimit {Δ : Fin (k+1) → Point d} (hne : Nondegenerate Δ)
    {n : ℕ} (hn : 0 < n) (q : Nat.Primes) :
    Tendsto (normalizedGramCount Δ n q) atTop (𝓝 (localFactor Δ n q)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (stableLevel Δ n q)] with t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => rw [normalized_stable hne hn q ht]; exact ih

theorem localFactor_good {Δ : Fin (k+1) → Point d} {n : ℕ} (q : Nat.Primes)
    (h : ¬ q.val ∣ discriminant Δ n) :
    localFactor Δ n q = normalizedGramCount Δ n q 1 := by
  simp [localFactor,stableLevel,Nat.factorization_eq_zero_of_not_dvd h]

end
end LottTheorems.Simplex.LocalGram

