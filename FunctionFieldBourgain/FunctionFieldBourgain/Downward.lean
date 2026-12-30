import FunctionFieldBourgain.Progressions

/-! Appendix C, the downward induction in Corollary C.2. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F : Type*} {ι : Type} [Field F] [Fintype F] [Fintype ι] {r : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [CharP F p]

def Above (F : Type*) [Field F] [Fintype F] (r : ι → ℕ) (j : ℕ) : Prop :=
  ∃ c C D : ℝ, 0 < c ∧ 0 < C ∧ 0 < D ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ (α : ι → Torus F) (η : ℝ), 0 ≤ η → η ≤ c*n →
      threshold F η ≤ ‖weyl r n α‖ₑ →
      ∀ i, j ≤ r i → Approx (r i) n (C*η+D) (α i)

theorem descend (he : EpsilonFree F p) (hi : Injective r)
    (hr : ∀ i, 0 < r i) (hp : ∀ i, p.Coprime (r i)) (j : ℕ)
    (h : Above F r (j+1)) : Above F r j := by
  obtain ⟨c,C,D,hc,hC,hD,N,hN⟩ := h
  let l := lowMap r j
  have hlo : ∀ i, 0 < l i := fun i => hr i
  have hin : Injective l := fun _ _ h => Subtype.ext (hi h)
  obtain ⟨c',C',D',hc',hC',hD',N',hN'⟩ := he _ (shadowMap p l)
    Subtype.val_injective shadow_pos
  let b : ℝ := Fintype.card ι+1
  have hb : 0 < b := by unfold b; positivity
  let δ := min c (min (c'/2) (1/(4*b*C)))
  have hδ : 0 < δ := by unfold δ; positivity
  let A := C + C' + j*b*C
  let B := D + D' + j*(b*D+3)
  refine ⟨δ,A,B,hδ,by unfold A; positivity,by unfold B; positivity,
    max (max N (2*N')) ⌈4*(b*D+3)⌉₊,?_⟩
  intro n hn α η hη hη' hu i hj
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp h₁
  have hn₃ := Nat.ceil_le.mp h₂
  have hη₁ := hη'.trans (mul_le_mul_of_nonneg_right (show δ ≤ c from min_le_left _ _)
    (by positivity))
  have hh := hN n hn₁ α η hη hη₁ hu
  rcases hj.eq_or_lt with hj|hj
  · have hδ₁ : δ ≤ c'/2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ₂ : δ * (4*b*C) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
    have h₃ : 4*b*C*η ≤ n := by
      linarith [mul_le_mul_of_nonneg_left hη' (show 0 ≤ 4*b*C by positivity),
        mul_le_mul_of_nonneg_right hδ₂ (show (0:ℝ) ≤ n by positivity)]
    let M := ⌊(n:ℝ)-b*(C*η+D)-2⌋₊
    have hM₁ : (M:ℝ) ≤ n-b*(C*η+D)-2 := Nat.floor_le (by linarith)
    have hM₂ : n-b*(C*η+D)-2 < (M:ℝ)+1 := Nat.lt_floor_add_one _
    have hm : (n:ℝ) ≤ 2*M := by linarith
    have hm₁ : N' ≤ M := by
      have hh : n ≤ 2*M := by exact_mod_cast hm
      omega
    have hm₂ : η ≤ c'*M := by
      linarith [mul_le_mul_of_nonneg_right hδ₁ (show (0:ℝ) ≤ n by positivity),
        mul_le_mul_of_nonneg_left hm hc'.le]
    obtain ⟨g,hg,hd,z,_,hz⟩ := high_progression hr (M:=M) (by positivity)
      (by change (M:ℝ)+b*(C*η+D) ≤ n; linarith) hh
    let i' : ↥(low r j) := ⟨i,mem_filter.mpr ⟨mem_univ _,hj.ge⟩⟩
    have htop : StarMax p l i' := max_star hlo
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mp (hp i)) (fun a =>
        (mem_filter.mp a.2).2.trans hj.le)
    rw [av_expand p] at hz
    have hu' := hN' M hm₁ _ η hη hm₂ (hu.trans hz) _ (htop.lift hlo)
    rw [top_coefficient hin hlo htop] at hu'
    change Approx (r i) M (C'*η+D') (multiplyFreq (α i) (g^(r i))) at hu'
    apply restore_approx hg _ _ hu'
    · have hd' : (g.natDegree:ℝ) ≤ b*(C*η+D)+3 := by
        unfold b
        linarith [show 0 ≤ C*η+D by positivity]
      rw [← hj]
      unfold A B
      linarith [mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α:=ℝ) j),
        mul_nonneg hC.le hη]
    · have hd' : (n:ℝ)-M ≤ b*(C*η+D)+3 := by linarith
      rw [← hj]
      unfold A B
      linarith [mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α:=ℝ) j),
        mul_nonneg hC.le hη]
  · apply approx_mono (hh i hj)
    unfold A B
    linarith [show 0 ≤ C'*η by positivity,show 0 ≤ (j:ℝ)*b*C*η by positivity,
      show 0 ≤ (j:ℝ)*(b*D+3) by positivity]

theorem epsilonfree43 (he : EpsilonFree F p) : CorollaryC2 F p := by
  intro ι _ r hi hr hp
  have ht : Above F r (maxR r+1) := by
    refine ⟨1,1,1,by norm_num,by norm_num,by norm_num,0,?_⟩
    intro n _ α η _ _ _ i hh
    exact ((maxR_le r i).not_gt hh).elim
  have h := Nat.decreasingInduction' (P:=Above F r)
    (fun j _ _ => descend he hi hr hp j) (Nat.zero_le _) ht
  obtain ⟨c,C,D,hc,hC,hD,N,hN⟩ := h
  exact ⟨c,C,D,hc,hC,hD,N,fun n hn α η hη hη' hu i =>
    hN n hn α η hη hη' hu i (Nat.zero_le _)⟩

end FunctionFieldBourgain
