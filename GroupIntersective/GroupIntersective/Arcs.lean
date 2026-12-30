import GroupIntersective.MinorMass

/-! The disjoint major intervals in §10. We integrate on the fundamental
interval [-2τ,1-2τ] so none of the major intervals wraps around an endpoint. -/
noncomputable section
open Real Finset MeasureTheory
namespace GroupIntersective

def fractions (D : ℝ) :=
  ((Icc 2 ⌊D⌋₊) ×ˢ (range ⌊D⌋₊)).filter fun p : ℕ × ℕ =>
    1 ≤ p.2 ∧ p.2 < p.1 ∧ p.2.Coprime p.1

theorem mem_fractions {D : ℝ} {q a : ℕ} :
    (q,a) ∈ fractions D ↔ 2 ≤ q ∧ (q:ℝ) ≤ D ∧ 1 ≤ a ∧ a < q ∧ a.Coprime q := by
  simp only [fractions,mem_filter,mem_product,mem_Icc,mem_range]
  constructor
  · rintro ⟨⟨⟨h1,h2⟩,_⟩,h3⟩
    exact ⟨h1,(Nat.le_floor_iff' (by omega)).mp h2,h3⟩
  · rintro ⟨h1,h2,h3,h4,h5⟩
    have ht := Nat.le_floor h2
    exact ⟨⟨⟨h1,ht⟩,by omega⟩,h3,h4,h5⟩

def fractionArc (τ : ℝ) (p : ℕ × ℕ) : Set ℝ :=
  Set.Icc ((p.2:ℝ)/p.1-τ) ((p.2:ℝ)/p.1+τ)

def away (D τ : ℝ) := ⋃ p ∈ fractions D, fractionArc τ p
def majorSet (D τ : ℝ) := Set.Icc (-τ) τ ∪ away D τ
def period (τ : ℝ) := Set.Icc (-(2*τ)) (-(2*τ)+1)

theorem away_measurable (D τ : ℝ) : MeasurableSet (away D τ) :=
  MeasurableSet.biUnion (fractions D).countable_toSet fun _ _ => measurableSet_Icc

theorem majorSet_measurable (D τ : ℝ) : MeasurableSet (majorSet D τ) :=
  measurableSet_Icc.union (away_measurable D τ)

structure Narrow (D τ : ℝ) : Prop where
  hD : 1 ≤ D
  ht : 0 < τ
  hsmall : 4*τ*D^2 < 1

namespace Narrow
variable {D τ : ℝ} (h : Narrow D τ)
include h

theorem small : 4*τ*D < 1 := by
  have ht := h.ht
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show D ≤ D^2 by nlinarith [h.hD])
    (by positivity)) h.hsmall

theorem one : 4*τ < 1 :=
  (le_mul_of_one_le_right (by have := h.ht; positivity : 0 ≤ 4*τ) h.hD).trans_lt h.small

theorem bounds {q a : ℕ} (hp : (q,a) ∈ fractions D) {ξ : ℝ}
    (hx : ξ ∈ fractionArc τ (q,a)) :
    τ < ξ ∧ ξ ≤ 1-2*τ ∧ (1:ℝ)/(2*q) ≤ ξ ∧ ξ ≤ 1-1/(2*q) := by
  obtain ⟨hq,hqd,ha,haq,_⟩ := mem_fractions.mp hp
  have hq0 : 0 < (q:ℝ) := by positivity
  have ht := h.ht
  have hs : 4*τ < 1/(q:ℝ) :=
    (lt_div_iff₀ hq0).mpr ((mul_le_mul_of_nonneg_left hqd (by positivity)).trans_lt h.small)
  have h1 : 1/(q:ℝ) ≤ a/(q:ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast ha) hq0.le
  have h2 : a/(q:ℝ) + 1/q ≤ 1 := by
    rw [← add_div,div_le_one hq0]
    exact_mod_cast haq
  have hh : 1/(2*(q:ℝ)) = (1/q)/2 := by ring
  change (a:ℝ)/q-τ ≤ ξ ∧ ξ ≤ a/(q:ℝ)+τ at hx
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [hx.1,hx.2]

theorem origin_disjoint : Disjoint (Set.Icc (-τ) τ) (away D τ) := by
  apply Set.disjoint_left.mpr
  intro ξ hx hξ
  obtain ⟨⟨q,a⟩,hp,hp'⟩ := Set.mem_iUnion₂.mp hξ
  exact (h.bounds hp hp').1.not_ge hx.2

theorem subset : majorSet D τ ⊆ period τ := by
  intro ξ hξ
  have ht := h.ht
  rcases hξ with hx|hx
  · exact ⟨by linarith [hx.1],by linarith [hx.2,h.one]⟩
  obtain ⟨⟨q,a⟩,hp,hp'⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨h1,h2,_⟩ := h.bounds hp hp'
  exact ⟨by linarith,by linarith⟩

theorem disjoint : (↑(fractions D) : Set (ℕ × ℕ)).Pairwise
    (Function.onFun Disjoint (fractionArc τ)) := by
  rintro ⟨q,a⟩ hp ⟨r,b⟩ hr hn
  obtain ⟨hq,hqd,_,_,ha⟩ := mem_fractions.mp hp
  obtain ⟨hr,hrd,_,_,hb⟩ := mem_fractions.mp hr
  have hq0 : 0 < (q:ℝ) := by positivity
  have hr0 : 0 < (r:ℝ) := by positivity
  have hdet : (a:ℤ)*r - (b:ℤ)*q ≠ 0 := by
    intro h
    have he : a*r = b*q := by exact_mod_cast sub_eq_zero.mp h
    have h1 := ha.symm.dvd_of_dvd_mul_left (show q ∣ a*r by rw [he]; exact dvd_mul_left _ _)
    have h2 := hb.symm.dvd_of_dvd_mul_left (show r ∣ b*q by rw [← he]; exact dvd_mul_left _ _)
    have hqr := Nat.dvd_antisymm h1 h2
    subst r
    have := mul_right_cancel₀ (by omega : q ≠ 0) he
    exact hn (by rw [this])
  have hl : 1 ≤ |(a:ℝ)*r - (b:ℝ)*q| := by exact_mod_cast Int.one_le_abs hdet
  have ht := h.ht
  apply Set.disjoint_left.mpr
  intro ξ h1 h2
  change (a:ℝ)/q-τ ≤ ξ ∧ ξ ≤ a/(q:ℝ)+τ at h1
  change (b:ℝ)/r-τ ≤ ξ ∧ ξ ≤ b/(r:ℝ)+τ at h2
  have hdiff : |a/(q:ℝ)-b/(r:ℝ)| ≤ 2*τ := by
    rw [abs_le]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  rw [div_sub_div _ _ hq0.ne' hr0.ne',mul_comm (q:ℝ) (b:ℝ),abs_div,
    abs_of_pos (mul_pos hq0 hr0),div_le_iff₀ (mul_pos hq0 hr0)] at hdiff
  have hh : (q:ℝ)*r ≤ D^2 := by rw [sq]; gcongr; linarith
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*τ), h.hsmall]

theorem contains {ξ θ : ℝ} {q : ℕ} {a : ℤ} (hx : ξ ∈ period τ)
    (hq : 0 < q) (ha : IsCoprime a (q:ℤ)) (he : ξ = a/(q:ℝ)+θ)
    (hqd : (q:ℝ) ≤ D) (hθ : |θ| ≤ τ) : ξ ∈ majorSet D τ := by
  have ht := h.ht
  have hq0 : 0 < (q:ℝ) := by positivity
  have hs : 4*τ < 1/(q:ℝ) :=
    (lt_div_iff₀ hq0).mpr ((mul_le_mul_of_nonneg_left hqd (by positivity)).trans_lt h.small)
  obtain ⟨h1,h2⟩ := abs_le.mp hθ
  obtain ⟨hx1,hx2⟩ := hx
  have ha0 : 0 ≤ a := by
    by_contra! hn
    have hh := div_le_div_of_nonneg_right (show (a:ℝ) ≤ -1 by exact_mod_cast (show a ≤ -1 by omega)) hq0.le
    rw [neg_div] at hh
    linarith
  have hlt : a < (q:ℤ) := by
    have hh : (a:ℝ)/q < 1 := by linarith
    exact_mod_cast (div_lt_one hq0).mp hh
  by_cases hz : a = 0
  · left
    rw [hz,Int.cast_zero,zero_div,zero_add] at he
    exact he.symm ▸ (show θ ∈ Set.Icc (-τ) τ from ⟨h1,h2⟩)
  right
  have hp : a.toNat.Coprime q := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,show a.natAbs = a.toNat by omega] at ha
    exact ha
  refine Set.mem_iUnion₂.mpr ⟨(q,a.toNat),mem_fractions.mpr
    ⟨by omega,hqd,by omega,by omega,hp⟩,?_⟩
  change (a.toNat:ℝ)/q-τ ≤ ξ ∧ ξ ≤ a.toNat/(q:ℝ)+τ
  rw [← Int.cast_natCast,Int.toNat_of_nonneg ha0]
  constructor <;> linarith

end Narrow
end GroupIntersective
