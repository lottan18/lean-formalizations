import FunctionFieldBourgain.Model

/-! Summation in Section 9. The logarithmic loss for denominator degree s
is O_q(s+1), and the degree pieces can be summed by Minkowski. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal

theorem geometric_linear (z : ℝ≥0∞) (s : Finset ℕ) :
    ∑ j ∈ s, ((j+1:ℕ) : ℝ≥0∞) * z^j ≤ ((1-z)⁻¹)^2 := by
  let A := s.sigma (fun j => range (j+1))
  let e (p : (j : ℕ) × ℕ) := (p.2,p.1-p.2)
  have he : Set.InjOn e A := by
    rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl h
    have hi := mem_range.mp (mem_sigma.mp hij).2
    have hk := mem_range.mp (mem_sigma.mp hkl).2
    simp only [e,Prod.mk.injEq] at h
    simp only [Sigma.mk.injEq]
    dsimp at hi hk
    exact ⟨by omega,heq_of_eq h.1⟩
  have h := ENNReal.sum_le_tsum (f:=fun p : ℕ × ℕ => z^p.1*z^p.2) (A.image e)
  rw [sum_image he,ENNReal.tsum_prod'] at h
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,ENNReal.tsum_geometric] at h
  rw [sq]
  apply le_trans _ h
  unfold A
  rw [sum_sigma]
  apply sum_le_sum
  intro i _
  conv_lhs => rw [← card_range (i+1),← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun j hj => by
    unfold e
    dsimp
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem scale_loss (N s q : ℕ) :
    9 * loss N (s*q^s) ≤ ((3 * (4*(q+1)+5) * (s+1) : ℕ) : ℝ≥0∞)^2 := by
  have h₁ : s*q^s ≤ 2^((q+1)*s) := by
    rw [add_mul,one_mul,pow_add,pow_mul,mul_comm s]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) Nat.lt_two_pow_self.le
  have h₂ : Nat.clog 2 ((s*q^s)^4-N) ≤ (q+1)*s*4 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left h₁ _)
  have hh : 9 * ((Nat.clog 2 ((s*q^s)^4-N)+1)^2+16) ≤ (3*(4*(q+1)+5)*(s+1))^2 := by
    let k := Nat.clog 2 ((s*q^s)^4-N)
    have hm : k + 5 ≤ (4*(q+1)+5)*(s+1) := by
      unfold k; nlinarith
    have hh' := Nat.pow_le_pow_left hm 2
    unfold k at hh'
    nlinarith
  unfold loss
  exact_mod_cast hh

theorem osc_sum_le {κ : Type*} (s : Finset κ) (u : κ → ℕ → ℂ) (τ : Times) (m : ℕ) :
    sqrtE (oscillation τ m (fun n => ∑ i ∈ s, u i n)) ≤
      ∑ i ∈ s, sqrtE (oscillation τ m (u i)) := by
  induction s using Finset.induction_on with
  | empty => simp [oscillation,block,sqrtE]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (oscTriangle τ m (u i) (fun n => ∑ j ∈ s, u j n)).trans (add_le_add_right ih _)

theorem minkowski_many {κ G : Type*} (s : Finset κ) (t : Finset G)
    (f : κ → G → ℝ≥0∞) :
    sqrtE (∑ x ∈ t, (∑ i ∈ s, f i x)^2) ≤ ∑ i ∈ s, sqrtE (∑ x ∈ t, (f i x)^2) := by
  induction s using Finset.induction_on with
  | empty => simp [sqrtE]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (sqrtE_minkowski t (f i) (fun x => ∑ j ∈ s, f j x)).trans (add_le_add_right ih _)

theorem osc_vector_sum {κ G : Type*} (s : Finset κ) (u : κ → ℕ → G → ℂ)
    (τ : Times) (m : ℕ) (B : κ → ℝ≥0∞)
    (h : ∀ i, ∑' x, oscillation τ m (fun n => u i n x) ≤ (B i)^2) :
    ∑' x, oscillation τ m (fun n => ∑ i ∈ s, u i n x) ≤ (∑ i ∈ s, B i)^2 := by
  let f (i : κ) (x) := sqrtE (oscillation τ m fun n => u i n x)
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun t => ?_
  have hf : sqrtE (∑ x ∈ t, oscillation τ m fun n => ∑ i ∈ s, u i n x) ≤ ∑ i ∈ s, B i := by
    apply le_trans _ ((minkowski_many s t f).trans ?_)
    · apply sqrtE_mono
      apply sum_le_sum
      intro x _
      have hh := ENNReal.pow_le_pow_left (n:=2)
        (osc_sum_le s (fun i n => u i n x) τ m)
      rw [sq_sqrtE] at hh
      exact hh
    · apply sum_le_sum
      intro i _
      simp only [f,sq_sqrtE]
      apply le_trans (sqrtE_mono ((ENNReal.sum_le_tsum _).trans (h i)))
      rw [sqrtE_sq]
  simpa only [sq_sqrtE] using ENNReal.pow_le_pow_left (n:=2) hf

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {r : ι → ℕ}

def majorPiece (r : ι → ℕ) (s n : ℕ) (g : (ι → F[X]) → ℂ) :=
  piece r s (weyl r s) n g

def majorModel (r : ι → ℕ) (g : (ι → F[X]) → ℂ) (n : ℕ) (x : ι → F[X]) :=
  ∑ s ∈ range n, majorPiece r s n g x

/-- Uniform Gauss decay, with z = q^(-γ). -/
def GaussDecay (F : Type*) [Field F] [Fintype F] (r : ι → ℕ) (B z : ℝ≥0∞) :=
  ∀ s, ∀ β ∈ centers F ι s, ‖weyl r s β‖ₑ ≤ B * z ^ s

def modelConstant (q : ℕ) (B z : ℝ≥0∞) :=
  (((3*(4*(q+1)+5) : ℕ) : ℝ≥0∞) * ((1-z)⁻¹)^2 * B)^2

theorem major_model_osc (hr : ∀ i, 0 < r i) {B z : ℝ≥0∞} (hd : GaussDecay F r B z)
    {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) (τ : Times) (m : ℕ) :
    ∑' x, oscillation τ m (fun n => majorModel r g n x) ≤
    modelConstant (Fintype.card F) B z * mass g := by
  let q := Fintype.card F
  let a := ((3*(4*(q+1)+5):ℕ) : ℝ≥0∞)
  let b (s : ℕ) := a * (↑(s+1) * z^s) * B * sqrtE (mass g)
  have hh (s) : ∑' x, oscillation τ m (fun n => majorPiece r s n g x) ≤ (b s)^2 := by
    apply (Crosc hr s (w:=weyl r s) (C:=(B*z^s)^2)
      (fun β hb => ENNReal.pow_le_pow_left (hd s β hb)) hg τ m).trans
    rw [degree_period]
    apply le_trans (mul_le_mul_of_nonneg_right (scale_loss _ _ _) (by positivity))
    unfold b a q
    rw [mul_pow _ (sqrtE _),sq_sqrtE,Nat.cast_mul]
    exact le_of_eq (by ring)
  have hu (x) : oscillation τ m (fun n => majorModel r g n x) =
      oscillation τ m (fun n => ∑ s ∈ range (τ.t m), majorPiece r s n g x) := by
    refine osc_congr fun n hn => sum_subset (range_mono hn) ?_
    intro s _ hs
    have ht := start_ge r s
    rw [mem_range] at hs
    simp [majorPiece,piece,show ¬ start r s ≤ n by omega]
  simp_rw [hu]
  apply (osc_vector_sum _ (fun s n => majorPiece r s n g) τ m b hh).trans
  unfold b
  rw [← sum_mul,← sum_mul,← mul_sum,mul_pow,sq_sqrtE]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold modelConstant
  exact ENNReal.pow_le_pow_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (geometric_linear z _) (by positivity)) (by positivity))

end FunctionFieldBourgain
