import FunctionFieldSarkozy.Truncated

/-! Lemma 3.7 and the separation of frequencies on the major arcs, Proposition 5.3. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {N D : ℕ}

def trivialOn (N : ℕ) (χ : AddChar K[X] ℂ) : Prop := ∀ f : K[X], f.natDegree ≤ N → χ f = 1

def plain (N : ℕ) (χ : AddChar K[X] ℂ) : ℂ := ∑ f ∈ box K N, χ f

def fourier (N : ℕ) (w : K[X] → ℝ) (χ : AddChar K[X] ℂ) : ℂ :=
  ∑ f ∈ box K N, (w f:ℂ) * χ f

theorem lemma_3_7 (N : ℕ) (χ : AddChar K[X] ℂ) :
    plain N χ = if trivialOn N χ then (Fintype.card K:ℂ)^(N+1) else 0 := by
  split
  · next h =>
    unfold plain
    rw [sum_congr rfl (g:=fun _ => (1:ℂ)) (fun f hf => h f (mem_box.mp hf))]
    simp [card_box]
  next h =>
    unfold trivialOn at h
    push Not at h
    obtain ⟨g,hg,hn⟩ := h
    refine eq_zero_of_mul_eq_self_left hn ?_
    unfold plain
    rw [mul_sum]
    refine sum_nbij' (fun f => g+f) (fun f => f-g) ?_ ?_ ?_ ?_ ?_
    · exact fun f hf => mem_box.mpr (natDegree_add_le_of_degree_le hg (mem_box.mp hf))
    · exact fun f hf => mem_box.mpr ((natDegree_sub_le f g).trans (max_le (mem_box.mp hf) hg))
    · intros; abel
    · intros; abel
    · exact fun f _ => (χ.map_add_eq_mul _ _).symm

theorem plain_one (K : Type*) [Field K] [Fintype K] (N : ℕ) :
    plain N (1 : AddChar K[X] ℂ) = (Fintype.card K:ℂ)^(N+1) := by
  simp [plain,card_box]

theorem plain_nonneg (N : ℕ) (χ : AddChar K[X] ℂ) : 0 ≤ (plain N χ).re := by
  rw [lemma_3_7]
  split
  · rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.ofReal_re]
    positivity
  · simp

theorem plain_le (N : ℕ) (χ : AddChar K[X] ℂ) :
    ‖plain N χ‖ ≤ (Fintype.card K:ℝ)^(N+1) := by
  rw [lemma_3_7]
  split <;> simp

omit [Fintype K] in
theorem small_trivial {χ : AddChar K[X] ℂ} (h : Small D χ) (h0 : trivialOn D χ) : χ = 1 := by
  obtain ⟨r,hr,hd,hχ⟩ := h
  apply AddChar.ext
  intro f
  have hu : (f%r).natDegree ≤ D := natDegree_le_of_degree_le
    ((degree_mod_lt f hr).le.trans (degree_le_of_natDegree_le hd))
  calc
    χ f = χ (f%r + r*(f/r)) := by rw [EuclideanDomain.mod_add_div]
    _ = 1 := by rw [AddChar.map_add_eq_mul,hχ,h0 _ hu,mul_one]
    _ = _ := (AddChar.one_apply _).symm

/-- The character ρ is the rational b/r, χ is x and their product is η.
The precision condition expresses |η| ≤ q^(D-N-deg r). -/
def OnArc (N D : ℕ) (χ ρ : AddChar K[X] ℂ) : Prop :=
  ∃ r : K[X], r ≠ 0 ∧ r.natDegree ≤ D ∧ (∀ f, ρ (r*f) = 1) ∧
    ∀ f : K[X], f.natDegree + D + 1 < N + r.natDegree → (ρ * χ) f = 1

omit [Fintype K] in
theorem zero_arc (N D : ℕ) : OnArc N D (1 : AddChar K[X] ℂ) 1 :=
  ⟨1,one_ne_zero,by simp,by simp,by simp⟩

omit [Fintype K] in
theorem arc_separation {χ ρ θ : AddChar K[X] ℂ} {B : ℕ} (hd : B + D + 1 < N)
    (ha : OnArc N D χ ρ) (hb : Small B θ) (ht : trivialOn N (θ * χ)) : θ = ρ := by
  obtain ⟨r,hr,hu,hρ,hη⟩ := ha
  have hsmall := small_mul hb (small_inv (show Small r.natDegree ρ from ⟨r,hr,le_rfl,hρ⟩))
  apply mul_inv_eq_one.mp
  apply small_trivial hsmall
  intro f hf
  rw [show θ * ρ⁻¹ = (θ*χ) * (ρ*χ)⁻¹ by group,AddChar.mul_apply,ht f (by omega),
    AddChar.inv_apply,hη _ (by rw [natDegree_neg]; omega),mul_one]

theorem proposition_5_3 {χ ρ : AddChar K[X] ℂ}
    (hd : N/4 + N/12 + N/12 + D + 1 < N) (ha : OnArc N D χ ρ) :
    fourier N (proxy N) χ = betaTrunc N ρ * plain N (ρ*χ) := by
  unfold fourier betaTrunc
  simp only [proxy_expansion,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp only [mul_assoc,← mul_sum,← AddChar.mul_apply]
  change coeff v * plain N (freq v * χ) = _
  split
  · next he => rw [he]
  next he =>
    by_cases hc : coeff v = 0
    · simp [hc]
    have hn : ¬trivialOn N (freq v * χ) := fun h =>
      he (arc_separation hd ha (small_freq hc) h)
    rw [lemma_3_7,if_neg hn,mul_zero,zero_mul]

end
end FunctionFieldSarkozy.Paper
