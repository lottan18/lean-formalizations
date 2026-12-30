import LottTheorems.Simplex.NearGrid

/-! Combining the real chart with the finite arithmetic bound.
The leading constant is independent of both the modulus and thickness. -/
namespace LottTheorems.Simplex
noncomputable section
open Finset Filter
open scoped Topology
namespace NearGrid

variable {K d M E : ℕ} {a δ μ : ℝ}

theorem mesh_card (ι : Type) [Finite ι] (ha : 0 ≤ a) (hμ : 0 < μ) :
    (a/μ)^(Nat.card ι) ≤ (Nat.card (Mesh ι a μ) : ℝ) := by
  unfold Mesh
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  exact pow_le_pow_left₀ (div_nonneg ha hμ.le) (Nat.lt_floor_add_one _).le _

def chartFactor (M E : ℕ) (a L : ℝ) : ℝ :=
  (1/(2*L))^E * (a/L)^(M-E)

theorem chartFactor_pos (M E : ℕ) {L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    0 < chartFactor M E a L := by
  unfold chartFactor
  positivity

theorem parameters_card {L m N : ℝ} (hE : K.choose 2 ≤ K*d)
    (hδ : 0 < δ) (ha : 0 < a) (hL : 0 < L) (hm : 0 < m) (hN : 0 < N)
    (hμ : μ = L*(m/N)) :
    chartFactor (K*d) (K.choose 2) a L * δ^(K.choose 2) * (N/m)^(K*d) ≤
      (Nat.card (Parameters K d δ a μ) : ℝ) := by
  have hμ' : 0 < μ := by rw [hμ]; positivity
  have h₁ := mesh_card (SimplexEdge K) (show 0 ≤ δ/2 by positivity) hμ'
  have h₂ := mesh_card (Fin (K*d-K.choose 2)) ha.le hμ'
  rw [← Nat.card_congr (simplexEdgeEnumeration K), Nat.card_fin] at h₁
  rw [Nat.card_fin] at h₂
  unfold Parameters
  rw [Nat.card_prod, Nat.cast_mul]
  apply le_trans _ (mul_le_mul h₁ h₂ (by positivity) (by positivity))
  have h₃ : (δ/2)/μ = 1/(2*L)*δ*(N/m) := by rw [hμ]; field_simp
  have h₄ : a/μ = a/L*(N/m) := by rw [hμ]; field_simp
  have h₅ : (N/m)^(K*d) = (N/m)^(K.choose 2) * (N/m)^(K*d-K.choose 2) := by
    rw [← pow_add,Nat.add_sub_of_le hE]
  unfold chartFactor
  rw [h₃,h₄,h₅,mul_pow,mul_pow,mul_pow]
  exact le_of_eq (by ring)

theorem count_scale {c C m N R A : ℝ} (hE : 2*E ≤ M)
    (hδ : 0 < δ) (hC : 0 < C) (hm : 0 < m) (hN : 0 < N) (hR : 0 ≤ R)
    (hr : c*m^M ≤ R*m^E) (hp : C*δ^E*(N/m)^M ≤ A) :
    c*C * (δ*N^2/m)^E * N^(M-2*E) ≤ R * A := by
  have hNe : (N^2)^E * N^(M-2*E) = N^M := by
    rw [← pow_mul,← pow_add,Nat.add_sub_of_le hE]
  apply le_trans _ (mul_le_mul ((div_le_iff₀ (by positivity : 0 < m^E)).mpr hr)
    hp (by positivity) hR)
  apply le_of_eq
  rw [div_pow,mul_pow,div_pow]
  field_simp
  linear_combination c*hNe

end NearGrid

open NearGrid

/-- A product chart for the distance map supplies the required lower
bound for tuples at small positive thickness in any fixed modulus. -/
theorem nearCounts_general {k d : ℕ} {Δ : Fin (k+1) → Point d}
    (hK : 3 ≤ k+1) (hd : 4*(k+1)+4 ≤ d)
    (chart : HasRealChart Δ) :
    NearCounts Δ := by
  obtain ⟨B,hB,a,ha,P,y,hchart⟩ := chart
  obtain ⟨c,hc,hres⟩ := residueEdgeCount_lower_general Δ (by omega)
  let M := (k+1)*d
  let E := (k+1).choose 2
  have he : 2*E ≤ M := by
    have h := Nat.add_one_mul_choose_eq k 1
    simp only [Nat.choose_one_right] at h
    exact (show 2*(k+1).choose 2 = (k+1)*k by linarith).trans_le
      (Nat.mul_le_mul_left _ (by omega))
  let C := chartFactor M E a (spacing P)
  have hC : 0 < C := chartFactor_pos M E ha (spacing_pos P)
  refine ⟨B,hB,a,c*C,ha,mul_pos hc hC,?_⟩
  intro m hm δ hδ hδa
  have : NeZero m := ⟨hm.ne'⟩
  have ht : Tendsto (fun N : ℕ => (m:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun N : ℕ => 4*d*((m:ℝ)/N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (4*(d:ℝ))
  filter_upwards [eventually_gt_atTop 0,ht.eventually_lt_const ha,
    ht'.eventually_lt_const (show 0 < δ/2 by positivity)] with N hN hs herr
  intro n hn
  let μ := spacing P * ((m:ℝ)/N)
  have hbound := count_mesh (Δ:=Δ) (n:=n) P y hδ hδa hN hs.le herr.le
    (show μ = _ from rfl) (hchart _ hn)
  have hcount := Nat.cast_le (α:=ℝ) |>.mpr hbound
  rw [Nat.cast_mul] at hcount
  have hr : c*(m:ℝ)^M ≤ (residueEdgeCount Δ m n : ℝ) * (m:ℝ)^E := by
    simpa only [M,E,Nat.mul_comm d (k+1)] using hres m n hm
  have hp := parameters_card (K:=k+1) (d:=d) (by change E ≤ M; omega) hδ ha
    (spacing_pos P) (show 0 < (m:ℝ) by positivity) (show 0 < (N:ℝ) by positivity)
    (show μ = _ from rfl)
  exact (count_scale he hδ hC (by positivity) (by positivity) (by positivity) hr hp).trans hcount

theorem nearCounts_of_chart {k d : ℕ} {Δ : Fin (k+1) → Point d}
    (hK : 3 ≤ k+1) (hd : 4*(k+1)+4 ≤ d)
    (_hG : ∀ i j, (16:ℤ) ∣ referenceGram Δ i j) (chart : HasRealChart Δ) :
    NearCounts Δ := nearCounts_general hK hd chart

end
end LottTheorems.Simplex

