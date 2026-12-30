import LottTheorems.Simplex.CountTransfer

/-! From a positive mass in a small real box and one congruence class to
a pointwise lower bound for the desired simplex count. -/
namespace LottTheorems.Simplex
open Finset Filter
open scoped Classical
noncomputable section
variable {K d N m : ℕ}

theorem close_family_card {δ : ℝ} (hm : 0 < m) (hr : 1 ≤ δ*(N:ℝ)^2/m)
    (w : EdgeTarget K) (S : Finset (EdgeTarget K))
    (hs : ∀ v ∈ S, CloseTargets N m δ v w) :
    (S.card:ℝ) ≤ (3*(δ*(N:ℝ)^2/m))^(K.choose 2) := by
  let r := δ*(N:ℝ)^2/m
  let I := Icc (-⌊r⌋ : ℤ) ⌊r⌋
  let T := Fintype.piFinset (fun _ : SimplexEdge K => I)
  let f (x : EdgeTarget K) : EdgeTarget K := fun e => w e + (m:ℤ)*x e
  have hm' : 0 < (m:ℝ) := by positivity
  have hsub : S ⊆ T.image f := by
    intro v hv
    choose x hx using fun e => (hs v hv e).1
    refine mem_image.mpr ⟨x,Fintype.mem_piFinset.mpr (fun e => ?_),?_⟩
    · have he := (hs v hv e).2
      rw [hx,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos hm',mul_comm] at he
      have h : |x e| ≤ ⌊r⌋ :=
        Int.le_floor.mpr (by rw [Int.cast_abs]; exact (le_div_iff₀ hm').mpr he)
      exact mem_Icc.mpr (abs_le.mp h)
    · funext e
      rw [show f x e = w e + (m:ℤ)*x e from rfl,← hx e,Pi.sub_apply]
      abel
  have hI : (I.card:ℝ) ≤ 3*r := by
    have h0 : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr (by dsimp [r]; linarith)
    have hh := Int.card_Icc_of_le (-⌊r⌋) ⌊r⌋ (by omega)
    have h : (I.card:ℝ) = (⌊r⌋:ℝ) + 1 - (-(⌊r⌋:ℝ)) := by exact_mod_cast hh
    rw [h]
    linarith [Int.floor_le r,show 1 ≤ r from hr]
  have hT : T.card = I.card^(K.choose 2) := by
    simp only [T,Fintype.card_piFinset,prod_const,card_univ,card_ordered_edges]
  have hle : (S.card:ℝ) ≤ T.card := by exact_mod_cast (card_le_card hsub).trans card_image_le
  rw [hT,Nat.cast_pow] at hle
  exact hle.trans (pow_le_pow_left₀ (by positivity) hI _)

theorem near_count_le {δ ε : ℝ} (hm : 0 < m) (hr : 1 ≤ δ*(N:ℝ)^2/m) (hε : 0 ≤ ε)
    (w : EdgeTarget K) (h : ∀ v : EdgeTarget K, CloseTargets N m δ v w →
      (targetCount d N v:ℝ) ≤ (targetCount d N w:ℝ) + ε) :
    ((nearTuples (d := d) N m δ w).card:ℝ) ≤
      (3*(δ*(N:ℝ)^2/m))^(K.choose 2) * ((targetCount d N w:ℝ) + ε) := by
  let V := nearTuples (d := d) N m δ w
  let S := V.image edgeDistance
  have hs (v) (hv : v ∈ S) : CloseTargets N m δ v w := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hz).2
  have hcard : V.card ≤ ∑ v ∈ S, targetCount d N v := by
    unfold targetCount
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_le_card fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,
      mem_image_of_mem edgeDistance hz⟩
  calc
    _ ≤ ∑ v ∈ S, (targetCount d N v : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _v ∈ S, ((targetCount d N w:ℝ) + ε) := sum_le_sum fun v hv => h v (hs v hv)
    _ = (S.card:ℝ)*((targetCount d N w:ℝ) + ε) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (close_family_card hm hr w S hs) (by positivity)

/-- A pointwise lower bound on an open interval of the scaled parameter. -/
def InteriorCounts (Δ : Fin K → Point d) : Prop :=
  ∃ B : ℕ, 1 < B ∧ ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, |(n:ℝ)/(N:ℝ)^2 - (3:ℝ)/(2*(B:ℝ)^2)| ≤ a →
      c * (N:ℝ)^(countExponent K d) ≤ ((configurationTuples Δ N n).card:ℝ)

theorem interiorCounts_of_near {Δ : Fin K → Point d} (hK : 2 ≤ K) (hd : 4*K+4 ≤ d)
    (hmat : BalancedMatrixBound K) (hnear : NearCounts Δ) : InteriorCounts Δ := by
  obtain ⟨B,hB,a,c,ha,hc,h⟩ := hnear
  let L := K.choose 2
  let b := c/(2*3^L)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨m,hm,δ,hδ,hδa,ht⟩ := targetCount_transfer hK hd hmat hb ha
  refine ⟨B,hB,a,b,ha,hb,?_⟩
  filter_upwards [ht,h m hm δ hδ hδa, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((m:ℝ)/δ)),eventually_gt_atTop 0] with N htrans hbox hN hn
  intro n hs
  have hm' : 0 < (m:ℝ) := by positivity
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  let r := δ*(N:ℝ)^2/m
  let Z := (N:ℝ)^(countExponent K d)
  have hr : 1 ≤ r := by
    apply (le_div_iff₀ hm').mpr
    rw [one_mul,mul_comm]
    exact (div_le_iff₀ hδ).mp (le_trans hN (by nlinarith : (N:ℝ) ≤ (N:ℝ)^2))
  have hle : c*r^L*Z ≤ (3*r)^L * ((targetCount d N (scaledTarget Δ n):ℝ) + b*Z) :=
    (hbox n hs).trans (near_count_le hm hr (by dsimp [Z]; positivity) _
      (fun v hv => htrans v _ hv))
  rw [targetCount_scaled] at hle
  let U := ((configurationTuples Δ N n).card:ℝ)
  have he : (3*r)^L * (2*(b*Z)) = c*r^L*Z := by
    rw [mul_pow]
    dsimp [b]
    field_simp
  have h3 : 0 < (3*r)^L := by
    have : 0 < r := by linarith
    positivity
  have : 2*(b*Z) ≤ U + b*Z := le_of_mul_le_mul_left (he.trans_le hle) h3
  change b*Z ≤ U
  linarith

end
end LottTheorems.Simplex
