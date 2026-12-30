import LottTheorems.Simplex.LocalCounts

/-! Explicit lower estimates for the local factors in Lemma 5.1. At odd
primes every Gram solution with independent rows lifts. At two we construct
a binary seed using four private coordinates per row and four shared ones. -/
namespace LottTheorems.Simplex
noncomputable section
open Matrix Finset LocalGram
variable {k d p : ℕ}

namespace LocalGram

theorem regular_first [NeZero p] (Δ : Fin (k+1) → Point d) (n : ℕ) :
    regularGramCount Δ p n ≤ Nat.card (Regular (target Δ n) d p 0 1) := by
  rw [show Regular (target Δ n) d p 0 1 =
      {Z : Rows k d (ZMod p) // ∃ X : Rows k d ℤ, red p X = Z ∧
        Good (target Δ n) p 0 1 X ∧ HasDual (red p X)} from by
    unfold Regular
    rw [pow_one]]
  have good (U : Rows k d (ZMod p)) (hU : residueGramEquations Δ p n U) :
      Good (target Δ n) p 0 1 (rep U) := by
    intro i j _
    have h : (((rep U i ⬝ᵥ rep U j : ℤ) - target Δ n i j : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sub, red_dot, red_rep, sub_eq_zero]
      simpa only [target, Int.cast_mul, Int.cast_natCast, dotProduct] using hU i j
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  refine Nat.card_le_card_of_injective
    (fun z : {U // residueGramEquations Δ p n U ∧ HasDual U} =>
      ⟨z.val,rep z.val,red_rep _,good z.val z.property.1,by rw [red_rep]; exact z.property.2⟩) ?_
  intro a b h
  have h' := congrArg Subtype.val h
  exact Subtype.ext h'

/-- Flatten a list of blocks into the available coordinates, extending
by zero. The inner products are kept over the integers. -/
def pad {m r : ℕ} (hd : m*r ≤ d) (x : Fin m → Fin r → ℤ) : Fin d → ℤ :=
  let e := finCongr (show d = m*r + (d-m*r) by omega)
  let y := fun j : Fin (m*r) => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  fun j => Fin.append y (0 : Fin (d-m*r) → ℤ) (e j)

theorem pad_dot {m r : ℕ} (hd : m*r ≤ d) (x y : Fin m → Fin r → ℤ) :
    pad hd x ⬝ᵥ pad hd y = ∑ i, x i ⬝ᵥ y i := by
  let e := finCongr (show d = m*r + (d-m*r) by omega)
  let z := fun (v : Fin m → Fin r → ℤ) (j : Fin (m*r)) =>
    v (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  let f (j : Fin (m*r + (d-m*r))) := Fin.append (z x) (0 : Fin (d-m*r) → ℤ) j *
    Fin.append (z y) (0 : Fin (d-m*r) → ℤ) j
  change (∑ j, f (e j)) = _
  rw [e.sum_comp, Fin.sum_univ_add]
  simp [f]
  let g (s : Fin m × Fin r) := x s.1 s.2 * y s.1 s.2
  change (∑ j, g (finProdFinEquiv.symm j)) = _
  rw [finProdFinEquiv.symm.sum_comp, Fintype.sum_prod_type]
  rfl

def binaryRows (i : Fin k) : Fin (k+1) → Fin 4 → ℤ :=
  Fin.cons (fun _ => 1) (fun j => if i=j then fun _ => 1 else 0)

def binaryDual (i : Fin k) : Fin (k+1) → Fin 4 → ℤ :=
  Fin.cons 0 (fun j => if i=j then ![1,0,0,0] else 0)

theorem binaryRows_gram (hd : (k+1)*4 ≤ d) (i j : Fin k) :
    pad hd (binaryRows i) ⬝ᵥ pad hd (binaryRows j) = if i=j then 8 else 4 := by
  rw [pad_dot, Fin.sum_univ_succ]
  simp only [binaryRows,Fin.cons_zero,Fin.cons_succ]
  have he (a : Fin k) :
      (if i=a then (fun _ : Fin 4 => (1:ℤ)) else 0) ⬝ᵥ
      (if j=a then (fun _ : Fin 4 => (1:ℤ)) else 0) =
        if i=a then (if j=a then 4 else 0) else 0 := by
    split_ifs <;> simp [dotProduct]
  simp only [he, sum_ite_eq, mem_univ, if_true]
  by_cases h : i=j <;> simp [dotProduct,h,eq_comm]

theorem binaryRows_dual (hd : (k+1)*4 ≤ d) (i j : Fin k) :
    pad hd (binaryDual i) ⬝ᵥ pad hd (binaryRows j) = if i=j then 1 else 0 := by
  rw [pad_dot, Fin.sum_univ_succ]
  simp only [binaryDual,binaryRows,Fin.cons_zero,Fin.cons_succ,zero_dotProduct,zero_add]
  have he (a : Fin k) :
      (if i=a then (![(1:ℤ),0,0,0]) else 0) ⬝ᵥ
      (if j=a then (fun _ : Fin 4 => (1:ℤ)) else 0) =
        if i=a then (if j=a then 1 else 0) else 0 := by
    split_ifs <;> simp [dotProduct,Fin.sum_univ_succ]
  simp only [he, sum_ite_eq, mem_univ, if_true]
  simp [eq_comm]

theorem binary_seed (Δ : Fin (k+1) → Point d) (n : ℕ) (hd : 4*(k+1) ≤ d)
    (hG : ∀ i j, (16:ℤ) ∣ referenceGram Δ i j) :
    1 ≤ Nat.card (Regular (target Δ n) d 2 1 2) := by
  have hd' : (k+1)*4 ≤ d := by omega
  let X : Rows k d ℤ := fun i => pad hd' (binaryRows i)
  let V : Rows k d ℤ := fun i => pad hd' (binaryDual i)
  have hX : Good (target Δ n) 2 1 2 X := by
    intro i j _
    change ((2:ℤ)^2 * (if i=j then (2:ℤ)^1 else 1)) ∣
      pad hd' (binaryRows i) ⬝ᵥ pad hd' (binaryRows j) - target Δ n i j
    rw [binaryRows_gram]
    have hT : (16:ℤ) ∣ target Δ n i j := dvd_mul_of_dvd_right (hG i j) _
    apply dvd_sub
    · split <;> norm_num
    · exact dvd_trans (by split <;> norm_num) hT
  have hV : HasDual (red 2 X) := by
    refine ⟨red 2 V, fun i j => ?_⟩
    rw [← red_dot]
    simp [V, X, binaryRows_dual]
  have : Nonempty (Regular (target Δ n) d 2 1 2) :=
    ⟨⟨red (2^2) X, X, rfl, hX, hV⟩⟩
  exact Nat.card_pos

end LocalGram

/-- At an odd prime, each residue solution with independent rows contributes
one unit of the first-level mass to the lower bound for the local density. -/
theorem odd_local_density_ge (Δ : Fin (k+1) → Point d) (ρ : GramLocalDensities Δ)
    (n : ℕ) (hn : 0 < n) (p : Nat.Primes) (hp : p.val ≠ 2) :
    (p.val : ℝ)^((k:ℝ)*((k:ℝ)+1-2*d)/2) * (regularGramCount Δ p.val n : ℝ) ≤ ρ.atPrime n p := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  have hu : IsUnit ((2:ℤ) : ZMod p.val) := by
    have hcop : p.val.Coprime 2 := p.property.coprime_iff_not_dvd.mpr
      (fun h => hp ((Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp h))
    simpa using (ZMod.isUnit_iff_coprime 2 p.val).mpr hcop.symm
  apply le_trans _ (mass_le_density (b:=0) Δ ρ n hn p (by simp) hu)
  unfold mass
  rw [show factor k d p.val (0+1) = (p.val:ℝ)^((k:ℝ)*((k:ℝ)+1-2*d)/2) by simp [factor]]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  exact_mod_cast regular_first (p:=p.val) Δ n

/-- The uniform binary lower bound for a reference shape scaled by a
multiple of four, including the case of a singular target modulo two. -/
theorem two_local_density_ge (Δ : Fin (k+1) → Point d) (ρ : GramLocalDensities Δ)
    (n : ℕ) (hn : 0 < n) (hd : 4*(k+1) ≤ d)
    (hG : ∀ i j, (16:ℤ) ∣ referenceGram Δ i j) :
    (2:ℝ)^((k:ℝ)*((k:ℝ)+1-2*d)) ≤ ρ.atPrime n ⟨2,Nat.prime_two⟩ := by
  apply le_trans _ (mass_le_density (b:=1) (μ:=1) Δ ρ n hn ⟨2,Nat.prime_two⟩
    (by norm_num) (by simp))
  change _ ≤ factor k d 2 2 * (Nat.card (Regular (target Δ n) d 2 1 2) : ℝ)
  have hfac : factor k d 2 2 = (2:ℝ)^((k:ℝ)*((k:ℝ)+1-2*d)) := by
    unfold factor
    push_cast
    congr 1
    ring
  rw [← hfac]
  exact le_mul_of_one_le_right (factor_pos _ _ _ _).le (by exact_mod_cast binary_seed Δ n hd hG)

end
end LottTheorems.Simplex
