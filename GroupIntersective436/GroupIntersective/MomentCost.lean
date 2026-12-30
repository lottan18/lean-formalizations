import GroupIntersective.GridDistribution

/-! An expansion by local functions. The degree counts coordinates and
the second parameter sums the supremum bounds term by term. Thus the
endpoint error is charged only on the coordinates touched by a monomial. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace GroupIntersective.GS

inductive Expansion (Q : Finset ℕ) : ℕ → ℝ → (Point → ℂ) → Prop where
  | atom {S : Finset ℕ} {r : ℕ} {M : ℝ} {g : Point → ℂ} (hs : S ⊆ Q)
      (hr : S.card ≤ r) (hl : ∀ x y : Point, (∀ i ∈ S, x i = y i) → g x = g y)
      (hb : ∀ x, ‖g x‖ ≤ M) : Expansion Q r M g
  | add {ι : Type} {r : ℕ} {M : ι → ℝ} {g : ι → Point → ℂ} (I : Finset ι)
      (h : ∀ i ∈ I, Expansion Q r (M i) (g i)) :
      Expansion Q r (∑ i ∈ I, M i) (fun x => ∑ i ∈ I, g i x)

variable {r s : ℕ} {Q : Finset ℕ} {f g : Point → ℂ} {M N X T : ℝ}

theorem Expansion.mul (hf : Expansion Q r M f) (hg : Expansion Q s N g) :
    Expansion Q (r+s) (M*N) (fun x => f x * g x) := by
  induction hf with
  | add I _ ih =>
    simp only [sum_mul]
    exact Expansion.add I ih
  | @atom A r M f ha hA hl hb =>
    induction hg with
    | add I _ ih =>
      simp only [mul_sum]
      exact Expansion.add I ih
    | @atom B s N g hc hB ht hu =>
      refine Expansion.atom (union_subset ha hc)
        ((card_union_le _ _).trans (Nat.add_le_add hA hB)) ?_ ?_
      · intro x y h
        rw [hl x y (fun i hi => h i (mem_union_left _ hi)),
          ht x y (fun i hi => h i (mem_union_right _ hi))]
      · intro x
        rw [norm_mul]
        exact mul_le_mul (hb x) (hu x) (norm_nonneg _) ((norm_nonneg _).trans (hb x))

theorem Expansion.pow (hf : Expansion Q r M f) (k : ℕ) :
    Expansion Q (r*k) (M^k) (fun x => (f x)^k) := by
  induction k with
  | zero =>
    simp only [mul_zero,pow_zero]
    exact Expansion.atom (empty_subset Q) (by simp) (fun _ _ _ => rfl) (fun _ => by simp)
  | succ k ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul hf

theorem Expansion.conjugate (hf : Expansion Q r M f) :
    Expansion Q r M (fun x => conj (f x)) := by
  induction hf with
  | add I _ ih =>
    simp only [map_sum]
    exact Expansion.add I ih
  | atom ha hA hl hb =>
    exact Expansion.atom ha hA (fun x y h => congrArg _ (hl x y h))
      (fun x => by simpa using hb x)

theorem Expansion.even (hf : Expansion Q r M f) (m : ℕ) :
    Expansion Q (r*(2*m)) (M^(2*m)) (fun x => ((‖f x‖^(2*m):ℝ):ℂ)) := by
  have h := (hf.mul hf.conjugate).pow m
  rw [show (r+r)*m = r*(2*m) by ring,←sq,←pow_mul] at h
  simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,←pow_mul] using h

theorem modulus_le {S : Finset ℕ} (hT : 1 ≤ T) (hQ : ∀ q ∈ S, (q:ℝ) ≤ T)
    (hr : S.card ≤ r) : (modulus S:ℝ) ≤ T^r := by
  rw [modulus,Nat.cast_prod]
  refine le_trans ?_ (pow_le_pow_right₀ hT hr)
  rw [←prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) hQ

theorem Expansion.compare (hf : Expansion Q r M f) (hX : 0 ≤ X) (hT : 1 ≤ T)
    (hp : ∀ q ∈ Q, 0 < q) (hc : (↑Q : Set ℕ).Pairwise Nat.Coprime)
    (ht : ∀ q ∈ Q, (q:ℝ) ≤ T) :
    (∑ n ∈ box X, (f (residues n)).re) ≤
      X * avg Q (fun x => (f x).re) + T^r*M := by
  induction hf with
  | @atom S r M g ha hA hl hb =>
    have he : ∀ x y : Point, (∀ i ∈ S, x i = y i) → (g x).re = (g y).re :=
      fun x y h => congrArg _ (hl x y h)
    rw [avg_trim ha hp he]
    refine (residue_compare hX (fun i hi => hp i (ha hi)) (hc.mono ha)
      he (fun x => (Complex.abs_re_le_norm _).trans (hb x))).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (modulus_le hT (fun i hi => ht i (ha hi)) hA) ((norm_nonneg _).trans (hb 0)))
  | add I _ ih =>
    simp only [Complex.re_sum,avg_sum,mul_sum,←sum_add_distrib]
    rw [sum_comm]
    exact sum_le_sum ih

end GroupIntersective.GS
