import OddPowers.Residues

/-! The finite version of (1.2)–(1.5) with all cⱼ = 0.
We halve the weights because the real transform already has a factor 2.
The cutoff 1 ≤ aⱼ ≤ M is imposed before applying orthogonality. -/

noncomputable section
open Real Finset CircleMethod
namespace OddPowers

variable {k s M n : ℕ} {ρ α : ℝ}

def tuples (s M : ℕ) := Fintype.piFinset (fun _ : Fin s => range M)

def total (k : ℕ) (a : Fin s → ℕ) := ∑ i, (a i+1)^k

def weight (k s M : ℕ) (ρ : ℝ) (n : ℕ) :=
  ∑ _a ∈ (tuples s M).filter (fun a => total k a = n), exp (-ρ*n)/2

lemma weight_zero (hn : n ∉ (tuples s M).image (total k)) : weight k s M ρ n = 0 := by
  have he : (tuples s M).filter (fun a => total k a = n) = ∅ := by
    ext a
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun h => hn (mem_image.mpr ⟨a,h⟩)
  simp [weight,he]

lemma weight_summable (k s M : ℕ) (ρ : ℝ) : Summable (weight k s M ρ) :=
  summable_of_ne_finset_zero (fun _ hn => weight_zero hn)

lemma weight_support (k s M : ℕ) (ρ : ℝ) : Supported k s (weight k s M ρ) := by
  intro n hn
  obtain ⟨a,ha,_⟩ := exists_ne_zero_of_sum_ne_zero hn
  exact ⟨fun i => a i+1,fun _ => Nat.succ_pos _,(mem_filter.mp ha).2⟩

lemma weight_transform (k s M : ℕ) (ρ α : ℝ) :
    transform (weight k s M ρ) α =
      ∑ a ∈ tuples s M, exp (-ρ*total k a) * wave (total k a) α := by
  let S := (tuples s M).image (total k)
  have he : ∀ n ∉ S, 2 * weight k s M ρ n * wave n α = 0 :=
    fun _ hn => by rw [weight_zero hn,mul_zero,zero_mul]
  have hi (a : Fin s → ℕ) (ha : a ∈ tuples s M) : total k a ∈ S := mem_image_of_mem _ ha
  rw [transform,tsum_eq_sum he,← sum_fiberwise_of_maps_to' hi
    (fun n => exp (-ρ*n) * wave n α)]
  refine sum_congr rfl ?_
  intro n _
  rw [weight,mul_sum,sum_mul]
  exact sum_congr rfl fun i _ => by ring

private lemma weighted_product (k : ℕ) (ρ α : ℝ) (a : Fin s → ℕ) :
    (∏ i, (term k α (a i+1) * (exp (-ρ * ((a i:ℝ)+1)^k):ℂ))).re =
      exp (-ρ*total k a) * wave (total k a) α := by
  have h (i : Fin s) : term k α (a i+1) * (exp (-ρ * ((a i:ℝ)+1)^k):ℂ) =
      Complex.exp ((-(ρ:ℂ)+2*π*Complex.I*α)*↑((a i+1)^k:ℕ)) := by
    rw [term,stdExp,Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [← Complex.exp_sum,← mul_sum,← Nat.cast_sum,Complex.exp_re]
  have hr (n : ℕ) :
      ((-(ρ:ℂ)+2*π*Complex.I*α)*(n:ℂ)).re = -ρ*n ∧
      ((-(ρ:ℂ)+2*π*Complex.I*α)*(n:ℂ)).im = n*π*2*α := by
    simp [Complex.mul_re,Complex.mul_im]
    ring
  rw [(hr _).1,(hr _).2,wave,Int.cast_natCast,total]

theorem weight_power (k s M : ℕ) (ρ α : ℝ) :
    transform (weight k s M ρ) α = (weighted k M ρ α ^ s).re := by
  let f (i : ℕ) := term k α (i+1) * (exp (-ρ * ((i:ℝ)+1)^k):ℂ)
  have he : weighted k M ρ α ^ s = ∑ a ∈ tuples s M, ∏ i, f (a i) := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using!
      prod_univ_sum (fun _ : Fin s => range M) (fun _ i => f i)
  rw [weight_transform,he,Complex.re_sum]
  exact sum_congr rfl fun a _ => (weighted_product k ρ α a).symm

end OddPowers
