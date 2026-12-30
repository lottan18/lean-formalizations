import OddPowers.Mixed

/-! # The s-independent bound (1.9)

This additional corollary uses the two-power case of Theorem 1.1.
Section 4 uses a new weight (4.1) in order to handle s > k. In Lean
we avoid a second major arc theorem by restricting the s-tuples to
two blocks of equal entries and applying the already checked estimate
on each residue class modulo s/2. This proves (1.9), not (4.2). -/

noncomputable section
open Finset
namespace OddPowers

variable {k N s m : ℕ} {σ : ℝ} {A : Finset ℕ}

private lemma duplicate (ha : Avoids k (m+m) A) {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A)
    (a : Fin 2 → ℕ) (hp : ∀ j, 0 < a j) : x ≠ y + m * ∑ j, a j^k := by
  let b : Fin (m+m) → ℕ := Fin.append (fun _ : Fin m => a 0) (fun _ : Fin m => a 1)
  have hb : ∀ i, 0 < b i := by
    intro i
    cases i using Fin.addCases <;> simp only [b,Fin.append_left,Fin.append_right] <;> exact hp _
  have he : ∑ i, b i^k = m * ∑ j, a j^k := by
    rw [Fin.sum_univ_add,Fin.sum_univ_two]
    simp only [b,Fin.append_left,Fin.append_right,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,mul_add]
  rw [← he]
  exact ha x hx y hy b hb

private def fibre (A : Finset ℕ) (m r : ℕ) := A.filter fun x => (x-1)%m = r
private def index (m x : ℕ) := (x-1)/m + 1

private lemma fibre_relation (hA : A ⊆ Icc 1 N) {r x y : ℕ}
    (hx : x ∈ fibre A m r) (hy : y ∈ fibre A m r) (t : ℕ)
    (h : index m x = index m y + t) : x = y + m*t := by
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have h₁ := (mem_Icc.mp (hA hx)).1
  have h₂ := (mem_Icc.mp (hA hy)).1
  unfold index at h
  have he : (x-1)/m = (y-1)/m+t := by omega
  have huv := Nat.mod_add_div (x-1) m
  have hvu := Nat.mod_add_div (y-1) m
  rw [he,mul_add] at huv
  omega

private lemma fibre_bound (hA : A ⊆ Icc 1 N) (ha : Avoids k (m+m) A)
    {B : ℝ} (h : ∀ S ⊆ Icc 1 N, Avoids k 2 S → (S.card:ℝ) ≤ B) (r : ℕ) :
    ((fibre A m r).card:ℝ) ≤ B := by
  have hi : Set.InjOn (index m) (fibre A m r) := by
    intro x hx y hy he
    simpa using fibre_relation hA hx hy 0 (by simpa using he)
  rw [← card_image_iff.mpr hi]
  apply h
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have := mem_Icc.mp (hA (mem_filter.mp hx).1)
    unfold index
    exact mem_Icc.mpr ⟨Nat.succ_pos _,by have := Nat.div_le_self (x-1) m; omega⟩
  intro i hi j hj a hp h'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  exact duplicate ha (mem_filter.mp hx).1 (mem_filter.mp hy).1 a hp
    (fibre_relation hA hx hy _ h')

theorem equation_1_9 (hk : 1 < k) (ho : Odd k) (hs : 0 < s) (he : Even s)
    (hσ : Admissible k σ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ A ⊆ Icc 1 N, Avoids k s A →
      (A.card:ℝ) ≤ C * (N:ℝ)^(1-σ/k+ε) := by
  obtain ⟨m,rfl⟩ := he
  have hm : 0 < m := by omega
  obtain ⟨C,hC,h⟩ := theorem_1_1 (s:=2) hk ho (by decide) (by decide) hk hσ ε hε
  refine ⟨m*C,by positivity,?_⟩
  intro N hN A hA ha
  have hf := sum_fiberwise_of_maps_to
    (show ∀ x ∈ A, (x-1)%m ∈ range m from fun x _ => mem_range.mpr (Nat.mod_lt _ hm))
    (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hf
  rw [← hf]
  apply le_trans (sum_le_sum (fun r _ => fibre_bound hA ha (h N hN) r))
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc]
  have h₁ := hσ.limit hk
  have h₂ : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h₃ := hσ.1
  have hu : σ ≤ min (((2:ℕ):ℝ)*σ) (1/2) := by
    rw [Nat.cast_ofNat]
    exact le_min (by linarith) (by nlinarith)
  have hv : σ/k ≤ save k (((2:ℕ):ℝ)*σ) := by
    rw [save,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)) (by positivity)

theorem equation_1_9_classical (hk : 1 < k) (ho : Odd k) (hs : 0 < s) (he : Even s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ A ⊆ Icc 1 N, Avoids k s A →
      (A.card:ℝ) ≤ C * (N:ℝ)^(1-(2:ℝ)^(1-(k:ℝ))/k+ε) :=
  equation_1_9 hk ho hs he (classical_admissible (odd_degree hk ho)) ε hε

end OddPowers
