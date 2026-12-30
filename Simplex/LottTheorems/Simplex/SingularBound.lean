import LottTheorems.Simplex.SingularTerm
import LottTheorems.Simplex.MajorKernelPhase

/-! A uniform positive lower bound for the finite arithmetic factor,
without a coprimality condition on the target multiplier. -/
namespace LottTheorems.Simplex
noncomputable section
open Finset LocalGram
variable {k d : ℕ}

theorem residueGramCount_lower_general (Δ : Fin (k+1) → Point d) (hd : 4*k+8 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m n : ℕ), 0 < m →
      c * (m:ℝ)^(d*k) ≤ (residueGramCount Δ m n : ℝ) * (m:ℝ)^((k+1).choose 2) := by
  classical
  refine ⟨1/2 * dyadicLower k d, mul_pos (by norm_num) (dyadicLower_pos _ _), ?_⟩
  intro m n hm
  apply (le_div_iff₀ (by positivity : 0 < (m:ℝ)^(d*k))).mp
  change _ ≤ finiteMass Δ m n
  rw [finiteMass_crt Δ hm.ne' n]
  let e : m.primeFactors ↪ Nat.Primes :=
    ⟨fun p => ⟨p.val,Nat.prime_of_mem_primeFactors p.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun a : Nat.Primes => a.val) h)⟩
  let S := univ.map e
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  let f (p : Nat.Primes) := if p = two then dyadicLower k d else 1
  let g (p : Nat.Primes) := 1 - 1/(p.val:ℝ)^2
  have hf (p : Nat.Primes) : 0 ≤ f p := by
    unfold f
    split
    · exact (dyadicLower_pos _ _).le
    · exact zero_le_one
  have hg (p : Nat.Primes) : 0 ≤ g p := by
    have h : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
    exact sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < (p.val:ℝ)^2)).mpr (by nlinarith))
  have hprod : dyadicLower k d ≤ ∏ p ∈ S, f p := by
    unfold f
    rw [prod_ite_eq' S two (fun _ => dyadicLower k d)]
    split
    · exact le_rfl
    · exact dyadicLower_le_one _ _
  have hle : (1:ℝ)/2 * dyadicLower k d ≤ ∏ p ∈ S, g p * f p := by
    rw [prod_mul_distrib]
    exact mul_le_mul (odd_factor_prod S) hprod (dyadicLower_pos _ _).le
      (prod_nonneg (fun p _ => hg p))
  unfold S at hle
  rw [prod_map] at hle
  apply hle.trans
  apply prod_le_prod (fun p _ => mul_nonneg (hg _) (hf _))
  intro p _
  have hp := Nat.prime_of_mem_primeFactors p.property
  have ht := hp.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors p.property)
  unfold f
  split
  · next hp2 =>
      have he : p.val = 2 := congrArg Subtype.val hp2
      apply le_trans (mul_le_of_le_one_left (dyadicLower_pos _ _).le
        (show g (e p) ≤ 1 from sub_le_self _ (by positivity)))
      rw [he] at ht ⊢
      exact finiteMass_two_general Δ n hd ht
  · next hp2 =>
      rw [mul_one]
      exact finiteMass_odd Δ n hp (fun h => hp2 (Subtype.ext h)) hd ht

theorem residueGramCount_lower (Δ : Fin (k+1) → Point d) (hd : 4*k+8 ≤ d)
    (_hG : ∀ i j, (16:ℤ) ∣ referenceGram Δ i j) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m n : ℕ), 0 < m →
      c * (m:ℝ)^(d*k) ≤ (residueGramCount Δ m n : ℝ) * (m:ℝ)^((k+1).choose 2) :=
  residueGramCount_lower_general Δ hd

variable {K m n : ℕ}

/-- Squared-distance constraints on vertex residues. -/
def residueEdgeEquations (Δ : Fin K → Point d) (m n : ℕ)
    (z : Fin K → Fin d → ZMod m) : Prop :=
  ∀ e : SimplexEdge K, ∑ t, (z e.1.1 t - z e.1.2 t)^2 =
    (n:ZMod m) * (edgeDistance Δ e : ZMod m)

def residueEdgeCount (Δ : Fin K → Point d) (m n : ℕ) : ℕ :=
  Nat.card {z // residueEdgeEquations Δ m n z}

theorem residueEdgeEquations_iff [NeZero m] (Δ : Fin K → Point d) (n : ℕ)
    (z : Fin K → Fin d → ZMod m) :
    residueEdgeEquations Δ m n z ↔
      ∀ e, (m:ℤ) ∣ edgeDistance (fun i => majorRep (z i)) e - (n:ℤ)*edgeDistance Δ e := by
  unfold residueEdgeEquations
  apply forall_congr'
  intro e
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  simp [edgeDistance,sqDist,majorRep]

private def vertexLift (v : Fin d → ZMod m) (X : Fin k → Fin d → ZMod m)
    (i : Fin (k+1)) : Fin d → ZMod m := v + (Fin.cons 0 X : Fin (k+1) → Fin d → ZMod m) i

private theorem vertexLift_good {Δ : Fin (k+1) → Point d} (v : Fin d → ZMod m)
    {X : Fin k → Fin d → ZMod m} (h : residueGramEquations Δ m n X) :
    residueEdgeEquations Δ m n (vertexLift v X) := by
  let W : Fin (k+1) → Fin d → ZMod m := Fin.cons 0 X
  let U : Fin (k+1) → Point d := fun i => Δ i - Δ 0
  have hg (i j : Fin (k+1)) : ∑ t, W i t * W j t = (n:ZMod m) * (latticeDot (U i) (U j) : ZMod m) := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [W,U,latticeDot]
    · simp [W,U,latticeDot]
    · simp [W,U,latticeDot]
    · exact h _ _
  intro e
  let i := e.val.1
  let j := e.val.2
  have hL : ∑ t, (vertexLift v X i t - vertexLift v X j t)^2 =
      ∑ t, W i t * W i t + ∑ t, W j t * W j t - 2 * ∑ t, W i t * W j t := by
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    change (v t + W i t - (v t + W j t))^2 = _
    ring
  have hR : edgeDistance Δ e =
      latticeDot (U i) (U i) + latticeDot (U j) (U j) - 2 * latticeDot (U i) (U j) := by
    unfold edgeDistance sqDist latticeDot
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    simp only [i,j,U,Pi.sub_apply]
    ring
  rw [hL,hg,hg,hg,hR]
  push_cast
  ring

/-- Each anchor and each Gram solution give a distinct tuple satisfying
all edge congruences, including for even moduli. -/
theorem residueGramCount_le_edge [NeZero m] (Δ : Fin (k+1) → Point d) (n : ℕ) :
    m^d * residueGramCount Δ m n ≤ residueEdgeCount Δ m n := by
  let A := (Fin d → ZMod m) × {X // residueGramEquations Δ m n X}
  let f : A → {z // residueEdgeEquations Δ m n z} :=
    fun a => ⟨vertexLift a.1 a.2.val,vertexLift_good a.1 a.2.property⟩
  have hi : Function.Injective f := by
    rintro ⟨v,X⟩ ⟨w,Y⟩ h
    have he (i : Fin (k+1)) := congrFun (congrArg Subtype.val h) i
    have hv : v = w := by simpa [f,vertexLift] using he 0
    subst w
    have hx : X.val = Y.val := by
      funext i
      simpa [f,vertexLift] using he i.succ
    exact Prod.ext rfl (Subtype.ext hx)
  simpa only [A,residueGramCount,residueEdgeCount,Nat.card_prod,Nat.card_fun,
    Nat.card_zmod,Nat.card_fin] using Nat.card_le_card_of_injective f hi

theorem residueEdgeCount_eq_filter [NeZero m] (Δ : Fin K → Point d) (n : ℕ) :
    residueEdgeCount Δ m n =
      #{z : Fin K → Fin d → ZMod m |
        ∀ e, (m:ℤ) ∣ edgeDistance (fun i => majorRep (z i)) e - (n:ℤ)*edgeDistance Δ e} := by
  unfold residueEdgeCount
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun z => by simp only [mem_filter,mem_univ,true_and,
    residueEdgeEquations_iff]

/-- The arithmetic factor for all vertices is bounded away from zero
uniformly in both the modulus and the target. -/
theorem residueEdgeCount_lower_general (Δ : Fin (k+1) → Point d) (hd : 4*k+8 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m n : ℕ), 0 < m →
      c * (m:ℝ)^(d*(k+1)) ≤ (residueEdgeCount Δ m n : ℝ) * (m:ℝ)^((k+1).choose 2) := by
  obtain ⟨c,hc,h⟩ := residueGramCount_lower_general Δ hd
  refine ⟨c,hc,?_⟩
  intro m n hm
  have : NeZero m := ⟨hm.ne'⟩
  have hle : (m:ℝ)^d * (residueGramCount Δ m n : ℝ) ≤ (residueEdgeCount Δ m n : ℝ) := by
    exact_mod_cast residueGramCount_le_edge (m:=m) Δ n
  rw [Nat.mul_succ,pow_add,← mul_assoc,mul_comm _ ((m:ℝ)^d)]
  apply (mul_le_mul_of_nonneg_left (h m n hm) (by positivity : 0 ≤ (m:ℝ)^d)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

theorem residueEdgeCount_lower (Δ : Fin (k+1) → Point d) (hd : 4*k+8 ≤ d)
    (_hG : ∀ i j, (16:ℤ) ∣ referenceGram Δ i j) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m n : ℕ), 0 < m →
      c * (m:ℝ)^(d*(k+1)) ≤ (residueEdgeCount Δ m n : ℝ) * (m:ℝ)^((k+1).choose 2) :=
  residueEdgeCount_lower_general Δ hd

end
end LottTheorems.Simplex

