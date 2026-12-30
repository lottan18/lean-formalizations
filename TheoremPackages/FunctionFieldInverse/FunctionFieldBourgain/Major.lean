import FunctionFieldBourgain.Sum

/-! Section 7. Widths of the major arcs, their separation and the exact
major arc formula. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {r : ι → ℕ}

def slack (r : ι → ℕ) (n : ℕ) := (n-1)/(4*(maxR r)^2) + 1

/-- The fractional-part inequality ord βᵢ < -rᵢn + n/(4r*²)
is represented by the number of initial zero coefficients. -/
def wide (r : ι → ℕ) (n : ℕ) (i : ι) := r i*n - slack r n

theorem slack_le (r : ι → ℕ) (n : ℕ) : slack r n ≤ (n-1)/4 + 1 := by
  have h : 4 ≤ 4*(maxR r)^2 := Nat.le_mul_of_pos_right _ (pow_pos (maxR_pos r) _)
  exact Nat.add_le_add_right (Nat.div_le_div_left h (by norm_num)) _

theorem wide_ge {s n} (hr : ∀ i, 0 < r i) (hn : start r s ≤ n) (i : ι) :
    2*s ≤ wide r n i := by
  have := start_ge r s
  have := slack_le r n
  unfold wide
  have := Nat.le_mul_of_pos_left n (hr i)
  omega

theorem protected_width {s n} (hr : ∀ i, 0 < r i) (hn : start r s ≤ n) (i : ι) :
    (r i-1)*n+s ≤ wide r n i := by
  have := start_ge r s
  have := slack_le r n
  rw [wide,Nat.sub_mul,one_mul]
  have := Nat.le_mul_of_pos_left n (hr i)
  omega

theorem unique_major {s t n} (hr : ∀ i, 0 < r i)
    (hs : start r s ≤ n) (ht : start r t ≤ n)
    {α β γ : ι → Torus F} (hb : β ∈ centers F ι s) (hc : γ ∈ centers F ι t)
    (h : InBox (wide r n) (α-β)) (h' : InBox (wide r n) (α-γ)) :
    β = γ ∧ s = t := by
  have hw (i) : s+t ≤ wide r n i := by
    have := wide_ge hr hs i
    have := wide_ge hr ht i
    omega
  have he := common_center (mem_centers.mp hb) (mem_centers.mp hc) hw hw h h'
  exact ⟨he,height_unique (mem_centers.mp hb) (he.symm ▸ mem_centers.mp hc)⟩

omit [Fintype F] in
theorem power_change {a b : F[X]} {n s : ℕ} (ha : a.degree < ↑n)
    (hb : b.degree < ↑s) (hs : s ≤ n) (k : ℕ) :
    ((a+b)^k-a^k).degree < ↑((k-1)*n+s) := by
  rw [add_comm a b,add_pow,sum_range_succ']
  simp only [pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,add_sub_cancel_right]
  apply (degree_sum_le _ _).trans_lt
  apply (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
  intro j hj
  have ht : j+1 ≤ k := mem_range.mp hj
  by_cases hz : b = 0
  · simp only [hz,zero_pow (Nat.succ_ne_zero j),zero_mul,degree_zero]
    exact WithBot.bot_lt_coe _
  rw [degree_eq_natDegree hz] at hb
  have hb' : b.natDegree < s := WithBot.coe_lt_coe.mp hb
  have ha' : a.natDegree ≤ n := by
    by_cases hu : a = 0
    · simp [hu]
    rw [degree_eq_natDegree hu] at ha
    exact (show a.natDegree < n from WithBot.coe_lt_coe.mp ha).le
  have hm : j+1 + (k-(j+1)) = k := by omega
  have hu : (j+1)*b.natDegree + (k-(j+1))*a.natDegree < (k-1)*n+s := by
    rw [show (k-1) = j + (k-(j+1)) by omega,add_mul,add_mul,one_mul]
    have h₁ := Nat.mul_le_mul_left j (hb'.le.trans hs)
    have h₂ := Nat.mul_le_mul_left (k-(j+1)) ha'
    omega
  apply degree_le_natDegree.trans_lt
  apply WithBot.coe_lt_coe.mpr
  apply lt_of_le_of_lt _ hu
  apply (natDegree_mul_le).trans
  rw [natDegree_natCast,add_zero]
  exact natDegree_mul_le.trans (Nat.add_le_add natDegree_pow_le natDegree_pow_le)

theorem phase_independent (hr : ∀ i, 0 < r i)
    {s n : ℕ} (hn : start r s ≤ n) {β : ι → Torus F} (h : InBox (wide r n) β)
    {a b : F[X]} (ha : a.degree < ↑n) (hb : b.degree < ↑s) :
    phase β (momentCurve r (a+b)) = phase β (momentCurve r a) := by
  unfold phase dotResidue
  congr 1
  apply sum_congr rfl
  intro i _
  apply sub_eq_zero.mp
  rw [← map_sub]
  have ht := start_ge r s
  exact (h i).mono (protected_width hr hn i) _ (mem_ball.mpr
    (power_change ha hb (by omega) _))

theorem phase_periodic {h : F[X]} {γ : ι → Torus F} (hh : Denominator h γ)
    (r : ι → ℕ) (y z : F[X]) :
    phase γ (momentCurve r (h*y+z)) = phase γ (momentCurve r z) := by
  unfold phase dotResidue
  congr 1
  apply sum_congr rfl
  intro i _
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact hh i _ (dvd_trans (show h ∣ h*y+z-z by rw [add_sub_cancel_right]; exact dvd_mul_right _ _)
    (sub_dvd_pow_sub_pow _ _ _))

theorem major_arc (hr : ∀ i, 0 < r i) {s n : ℕ} (hn : start r s ≤ n)
    {α γ : ι → Torus F} (hc : γ ∈ centers F ι s) (h : InBox (wide r n) (α-γ)) :
    weyl r n α = weyl r s γ * weyl r n (α-γ) := by
  obtain ⟨g,hm,rfl,hh⟩ := (mem_centers.mp hc).1
  have ht := start_ge r g.natDegree
  have hgn : g.natDegree ≤ n := by omega
  let β := α - γ
  let J (y : F[X]) := phase β (momentCurve r (g*y))
  have he (z) (hz : z ∈ ball F g.natDegree) (y) (hy : y ∈ ball F (n-g.natDegree)) :
      phase β (momentCurve r (g*y+z)) = J y := by
    have ha := deg_reassemble hm hgn (mem_ball.mp hy) (b:=0) (by simp)
    rw [add_zero] at ha
    exact phase_independent hr hn h ha (mem_ball.mp hz)
  have hα : weyl r n α = (Fintype.card F:ℂ)⁻¹ ^ n *
      ((∑ z ∈ ball F g.natDegree, phase γ (momentCurve r z)) *
        ∑ y ∈ ball F (n-g.natDegree), J y) := by
    rw [weyl,foliate hm hgn,sum_mul]
    congr 1
    refine sum_congr rfl fun z hz => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [← he z hz y hy,← phase_periodic hh r y z]
    have hv (x) : phase α x = phase γ x * phase β x := by
      rw [show α = γ+β by unfold β; abel]
      simp [phase,dotResidue,sum_add_distrib,AddChar.map_add_eq_mul]
    exact hv _
  have hβ : weyl r n (α-γ) = (Fintype.card F:ℂ)⁻¹ ^ n *
      ((Fintype.card F:ℂ)^g.natDegree * ∑ y ∈ ball F (n-g.natDegree), J y) := by
    rw [weyl,foliate hm hgn]
    congr 1
    rw [sum_congr rfl (fun z hz => sum_congr rfl (he z hz)),sum_const,nsmul_eq_mul,
      card_ball,Nat.cast_pow]
  rw [hα,hβ,weyl,inv_pow]
  have hq : (Fintype.card F:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [inv_pow]
  field_simp

end FunctionFieldBourgain
