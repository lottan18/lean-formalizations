import FunctionFieldBourgain.Printed
import Mathlib.Data.Nat.Choose.Lucas

/-! Appendix B. Lucas order, shadow, maximal exponents, and the
binomial expansion after passing to an affine progression. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {p : ℕ} [Fact p.Prime]
  {r : ι → ℕ}

omit [Fact p.Prime] in
theorem Below.le {a b : ℕ} (h : Below p a b) : a ≤ b := by
  by_contra! hh
  exact h (by rw [Nat.choose_eq_zero_of_lt hh]; exact dvd_zero _)

theorem Below.refl (p : ℕ) [Fact p.Prime] (a : ℕ) : Below p a a := by
  unfold Below
  rw [Nat.choose_self]
  exact (Fact.out : p.Prime).not_dvd_one

theorem Below.trans {a b c : ℕ} (h : Below p a b) (h' : Below p b c) : Below p a c := by
  intro he
  have hh : p ∣ c.choose b * b.choose a := by rw [Nat.choose_mul h.le]; exact dvd_mul_of_dvd_left he _
  exact ((Fact.out : p.Prime).dvd_mul.mp hh).elim h' h

def shadow (p : ℕ) (r : ι → ℕ) := (range (maxR r+1)).filter (InShadow p r)

omit [Fact p.Prime] in
@[simp] theorem mem_shadow {a : ℕ} : a ∈ shadow p r ↔ InShadow p r a := by
  rw [shadow,mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨_,i,hi⟩
  exact mem_range.mpr (Nat.lt_succ_of_le (hi.le.trans (maxR_le _ _)))

def shadowMap (p : ℕ) (r : ι → ℕ) : ↥(shadow p r) → ℕ := Subtype.val

omit [Fact p.Prime] in
theorem shadow_pos (j : ↥(shadow p r)) : 0 < shadowMap p r j := (mem_shadow.mp j.2).1

def liftIndex (p : ℕ) [Fact p.Prime] {r : ι → ℕ} (hr : ∀ i, 0 < r i) (i : ι) :
    ↥(shadow p r) := ⟨r i,mem_shadow.mpr ⟨hr i,i,Below.refl _ _⟩⟩

theorem StarMax.lift {i} (h : StarMax p r i) (hr : ∀ i, 0 < r i) :
    StarMax p (shadowMap p r) (liftIndex p hr i) := by
  refine ⟨h.1,?_,?_⟩
  · rintro ν hν ⟨hh,j,hj⟩
    obtain ⟨_,k,hk⟩ := mem_shadow.mp j.2
    exact h.2.1 ν hν ⟨hh,k,hj.trans hk⟩
  · intro j hj
    obtain ⟨_,k,hk⟩ := mem_shadow.mp j.2
    exact le_antisymm hj.le (hk.le.trans (h.2.2 k (hj.trans hk)).ge)

omit [Fintype ι] in
theorem StarMax.linear {i} (h : StarMax p r i) (hr : ∀ i, 0 < r i) (hi : r i = 1)
    (j : ι) : r j = 1 := by
  obtain ⟨v,a,ha,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (hr j).ne' p (Fact.out : p.Prime).ne_one
  have hh : Below p (p^v) (r j) := by
    have hu := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p:=p) (k:=v) (a:=a) (b:=1)
    rw [mul_one,Nat.choose_one_right] at hu
    rw [he]
    exact fun ht => ha ((hu.dvd_iff dvd_rfl).mp ht)
  by_cases hv : v = 0
  · rw [hv,pow_zero] at hh
    exact ((h.2.2 j (hi.symm ▸ hh)).symm.trans hi)
  · exact (h.2.1 _ (Nat.pos_of_ne_zero hv)
      (by rw [hi,mul_one]; exact ⟨pow_pos (Fact.out : p.Prime).pos _,j,hh⟩)).elim

omit [Fintype ι] in
theorem max_star {i} (hr : ∀ i, 0 < r i) (hp : ¬ p ∣ r i)
    (hm : ∀ j, r j ≤ r i) : StarMax p r i := by
  refine ⟨hp,?_,fun j h => le_antisymm h.le (hm j)⟩
  rintro ν hv ⟨_,j,hj⟩
  have hh : 1 < p^ν := one_lt_pow₀ (Fact.out : p.Prime).one_lt hv.ne'
  exact (lt_mul_of_one_lt_left (hr i) hh).not_ge (hj.le.trans (hm j))

def multiplyFreq (α : Torus F) (g : F[X]) : Torus F := α.comp (LinearMap.mulLeft F g)

omit [Fintype F] in
@[simp] theorem multiplyFreq_apply (α : Torus F) (g y : F[X]) :
    multiplyFreq α g y = α (g*y) := rfl

def binomFactor (k j : ℕ) (g z : F[X]) := g^j*z^(k-j)*(k.choose j:F[X])

def expand (p : ℕ) (r : ι → ℕ) (α : ι → Torus F) (g z : F[X])
    (j : ↥(shadow p r)) : Torus F :=
  ∑ i, multiplyFreq (α i) (binomFactor (r i) j g z)

variable [CharP F p]

omit [Fintype F] [Fact p.Prime] in
theorem binomFactor_zero {k j : ℕ} (h : ¬ Below p j k) (g z : F[X]) :
    binomFactor k j g z = 0 := by
  have hd : p ∣ k.choose j := not_not.mp h
  unfold binomFactor
  rw [(CharP.cast_eq_zero_iff F[X] p _).mpr hd,mul_zero]

omit [Fintype F] in
theorem top_coefficient (hi : Injective r) (hr : ∀ i, 0 < r i) {i : ι}
    (h : StarMax p r i) (α : ι → Torus F) (g z : F[X]) :
    expand p r α g z (liftIndex p hr i) = multiplyFreq (α i) (g^(r i)) := by
  rw [expand,sum_eq_single i]
  · simp [liftIndex,binomFactor]
  · intro j _ hj
    have hh : ¬ Below p (r i) (r j) := fun ht => hj (hi (h.2.2 j ht).symm)
    apply LinearMap.ext
    intro y
    simp [liftIndex,binomFactor_zero hh]
  · simp

omit [Fintype F] in
theorem expand_single (p : ℕ) [Fact p.Prime] [CharP F p] (r : ι → ℕ) (i : ι)
    (g z y : F[X]) :
    (g*y+z)^(r i) = z^(r i) + ∑ j ∈ shadow p r, binomFactor (r i) j g z * y^j := by
  have h0 : 0 ∉ shadow p r := fun h => (mem_shadow.mp h).1.false
  rw [add_pow,show z^(r i) = binomFactor (r i) 0 g z * y^0 by simp [binomFactor],
    ← sum_insert (f:=fun j => binomFactor (r i) j g z * y^j) h0]
  apply sum_congr_of_eq_on_inter
  · intro j _ hj
    have hx : ¬ Below p j (r i) := by
      intro hh
      exact hj (mem_insert.mpr (or_iff_not_imp_left.mpr
        (fun ht => mem_shadow.mpr ⟨Nat.pos_of_ne_zero ht,i,hh⟩)))
    have hd : p ∣ (r i).choose j := not_not.mp hx
    rw [(CharP.cast_eq_zero_iff F[X] p _).mpr hd,mul_zero]
  · intro j _ hj
    have ht : r i < j := by rw [mem_range] at hj; omega
    simp [binomFactor,Nat.choose_eq_zero_of_lt ht]
  · intro j _ _
    unfold binomFactor
    rw [mul_pow]
    ring

theorem phase_expand (p : ℕ) [Fact p.Prime] [CharP F p] (r : ι → ℕ)
    (α : ι → Torus F) (g z y : F[X]) :
    phase α (momentCurve r (g*y+z)) =
    phase α (momentCurve r z) * phase (expand p r α g z) (momentCurve (shadowMap p r) y) := by
  simp only [phase,dotResidue,← AddChar.map_add_eq_mul]
  congr 1
  simp only [momentCurve,expand_single p r _ g z y,map_add,map_sum,sum_add_distrib]
  congr 1
  rw [sum_comm]
  simp only [expand,LinearMap.sum_apply,multiplyFreq_apply,shadowMap]
  exact (sum_coe_sort (shadow p r) (fun j => ∑ i, α i (binomFactor (r i) j g z * y^j))).symm

end FunctionFieldBourgain
