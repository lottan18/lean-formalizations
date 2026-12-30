import FunctionFieldBourgain.LLWSieve

/-! # The moment and large-sieve argument in (3.7)–(3.9)
The map f records all independent power sums other than h_k. The map g
records h_k. Grouping the tuples by both values yields b(h). -/
noncomputable section
namespace FunctionFieldBourgain.LLWProof
open Polynomial Finset
open scoped Classical
variable {F ι T J : Type*} [Field F] [Fintype F] [DecidableEq J] {L : ℕ}

def multiplicity (A : Finset T) (f : T → J) (g : T → F[X]) (h : J) (x : F[X]) : ℕ :=
  (A.filter (fun t => f t = h ∧ g t = x)).card

theorem square_multiplicity (A : Finset T) (H : Finset J)
    (f : T → J) (g : T → F[X]) (hf : ∀ t ∈ A, f t ∈ H) (hg : ∀ t ∈ A, g t ∈ ball F L) :
    (∑ h ∈ H, ∑ x ∈ ball F L, (multiplicity A f g h x:ℝ)^2) =
      ∑ t ∈ A, ∑ u ∈ A, if f u = f t ∧ g u = g t then (1:ℝ) else 0 := by
  let Y := fun t => (f t,g t)
  have hY : ∀ t ∈ A, Y t ∈ H ×ˢ ball F L := fun t ht => mem_product.mpr ⟨hf t ht,hg t ht⟩
  rw [← sum_fiberwise_of_maps_to hY (fun t =>
    ∑ u ∈ A, if f u = f t ∧ g u = g t then (1:ℝ) else 0),sum_product]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro x _
  have he : (A.filter fun t => Y t = (h,x)) = A.filter (fun t => f t = h ∧ g t = x) := by
    ext t; simp [Y]
  rw [he]
  symm
  rw [sum_eq_card_nsmul (b:=(multiplicity A f g h x:ℝ)) (fun t ht => ?_),nsmul_eq_mul]
  · simp [multiplicity,pow_two]
  · obtain ⟨_,hf',hg'⟩ := mem_filter.mp ht
    rw [hf',hg',sum_boole,multiplicity]

theorem group_moments (A : Finset T) (H : Finset J)
    (f : T → J) (g : T → F[X]) (hf : ∀ t ∈ A, f t ∈ H) (hg : ∀ t ∈ A, g t ∈ ball F L)
    (Z : J → ℂ) (α : Torus F) :
    (∑ t ∈ A, Z (f t) * traceCharacter F (α (g t))) =
      ∑ h ∈ H, Z h * ∑ x ∈ ball F L, (multiplicity A f g h x:ℂ) * traceCharacter F (α x) := by
  let Y := fun t => (f t,g t)
  have hY : ∀ t ∈ A, Y t ∈ H ×ˢ ball F L := fun t ht => mem_product.mpr ⟨hf t ht,hg t ht⟩
  rw [← sum_fiberwise_of_maps_to hY,sum_product]
  apply sum_congr rfl
  intro h _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  have he : (A.filter fun t => Y t = (h,x)) = A.filter (fun t => f t = h ∧ g t = x) := by
    ext t; simp [Y]
  rw [he,sum_eq_card_nsmul (b:=Z h * traceCharacter F (α x)) (fun t ht => ?_),nsmul_eq_mul]
  · rw [multiplicity,mul_left_comm]
  · obtain ⟨_,hf',hg'⟩ := mem_filter.mp ht
    rw [hf',hg']

/-- Cauchy in (3.9), and the large sieve for the remaining k-coordinate. -/
theorem moment_sieve (A : Finset T) (H : Finset J)
    (f : T → J) (g : T → F[X]) (hf : ∀ t ∈ A, f t ∈ H) (hg : ∀ t ∈ A, g t ∈ ball F L)
    (S : Finset ι) (α : ι → Torus F)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬Close L (α i - α j))
    (Z : ι → J → ℂ) (hZ : ∀ i h, ‖Z i h‖ = 1) :
    (∑ i ∈ S, ‖∑ t ∈ A, Z i (f t) * traceCharacter F (α i (g t))‖^2) ≤
      H.card * (Fintype.card F:ℝ)^L *
      ∑ t ∈ A, ∑ u ∈ A, if f u = f t ∧ g u = g t then (1:ℝ) else 0 := by
  let b (h) (x) := (multiplicity A f g h x:ℂ)
  let T' (i) (h) := ∑ x ∈ ball F L, b h x * traceCharacter F (α i x)
  have hcs (i) : ‖∑ t ∈ A, Z i (f t) * traceCharacter F (α i (g t))‖^2 ≤
      H.card * ∑ h ∈ H, ‖T' i h‖^2 := by
    rw [group_moments A H f g hf hg]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    simpa only [norm_mul,hZ,one_pow,sum_const,nsmul_eq_mul,mul_one,T',b] using
      sum_mul_sq_le_sq_mul_sq H (fun _ => (1:ℝ)) (fun h => ‖T' i h‖)
  apply (sum_le_sum (fun i _ => hcs i)).trans
  rw [← mul_sum,sum_comm,← square_multiplicity A H f g hf hg,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro h _
  simpa only [T',b,Complex.norm_natCast] using large_sieve S α hs (b h)

end FunctionFieldBourgain.LLWProof
