import FunctionFieldBourgain.Assembly
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-! Arithmetic of rational centers and their reduced denominators. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

def Kills (h : F[X]) (β : Torus F) : Prop := ∀ y, h ∣ y → β y = 0

/-- For β = a/h this is exactly the monic reduced denominator h/(a,h). -/
def Reduced (h : F[X]) (β : Torus F) :=
  h.Monic ∧ Kills h β ∧ ∀ g : F[X], Kills g β → h ∣ g

omit [Fintype F] in
theorem reduce {β : Torus F} {h : F[X]} (hm : h.Monic) (hk : Kills h β) :
    ∃ g : F[X], Reduced g β := by
  let P (n : ℕ) := ∃ g : F[X], g.Monic ∧ g.natDegree = n ∧ Kills g β
  have hp : ∃ n, P n := ⟨_,h,hm,rfl,hk⟩
  obtain ⟨g,gm,gd,gh⟩ := Nat.find_spec hp
  refine ⟨g,gm,gh,?_⟩
  intro u hu
  apply (modByMonic_eq_zero_iff_dvd gm).mp
  by_contra hz
  have he : Kills (u %ₘ g) β := by
    intro y hy
    obtain ⟨z,rfl⟩ := hy
    have hh := hu (u*z) (dvd_mul_right _ _)
    rw [← modByMonic_add_div u g] at hh
    rw [add_mul,map_add,gh _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),add_zero] at hh
    exact hh
  have he' : Kills (normalize (u %ₘ g)) β := fun y hy => he y (normalize_dvd_iff.mp hy)
  have h₁ : Nat.find hp ≤ (normalize (u %ₘ g)).natDegree :=
    Nat.find_min' hp ⟨_,monic_normalize hz,rfl,he'⟩
  have h₂ := natDegree_le_of_dvd (normalize_associated (u %ₘ g)).dvd hz
  have h₃ := degree_modByMonic_lt u gm
  rw [degree_eq_natDegree hz,degree_eq_natDegree gm.ne_zero] at h₃
  exact (WithBot.coe_lt_coe.mp h₃).not_ge (gd.le.trans (h₁.trans h₂))

omit [Fintype F] in
theorem kills_of_close {β : Torus F} {h : F[X]} (hm : h.Monic) (hk : Kills h β)
    (hf : ∀ x : F[X], x ≠ 0 → x.natDegree < h.natDegree → β x = 0) :
    β = 0 := by
  apply LinearMap.ext
  intro f
  change β f = 0
  have he : β (f %ₘ h) = 0 := by
    by_cases hz : f %ₘ h = 0
    · rw [hz,map_zero]
    have ht := degree_modByMonic_lt f hm
    rw [degree_eq_natDegree hz,degree_eq_natDegree hm.ne_zero] at ht
    exact hf _ hz (WithBot.coe_lt_coe.mp ht)
  have hh := congrArg β (modByMonic_add_div f h)
  rw [map_add,he,hk _ (dvd_mul_right _ _),add_zero] at hh
  exact hh.symm

omit [Fintype F] in
theorem lcm_denominator {β : ι → Torus F} {g : ι → F[X]} (hg : ∀ i, Reduced (g i) (β i)) :
    (univ.lcm g).Monic ∧ Denominator (univ.lcm g) β ∧
    (∀ h, Denominator h β → univ.lcm g ∣ h) ∧
    (univ.lcm g).natDegree ≤ ∑ i, (g i).natDegree := by
  have hn (i) (_ : i ∈ univ) := (hg i).1.ne_zero
  have hh := monic_normalize (Finset.lcm_ne_zero_iff.mpr hn)
  rw [Finset.normalize_lcm] at hh
  refine ⟨hh,fun i _ hy => (hg i).2.1 _ (dvd_trans (dvd_lcm (mem_univ i)) hy),
    fun _ h => Finset.lcm_dvd (fun i _ => (hg i).2.2 _ (h i)),?_⟩
  have hl := natDegree_le_of_dvd (univ.lcm_dvd_prod g) (prod_ne_zero_iff.mpr hn)
  rwa [natDegree_prod _ _ hn] at hl

omit [Fintype F] in
/-- Pigeonholing the reduced denominators hᵢ. -/
theorem large_denominator {s : ℕ} {β : ι → Torus F} (hs : Height β s) (hp : 0 < s) :
    ∃ i, ∃ g : F[X], Reduced g (β i) ∧ s ≤ Fintype.card ι * g.natDegree := by
  obtain ⟨⟨h,hm,hd,hβ⟩,hmin⟩ := hs
  choose g hg using (fun i => reduce (β:=β i) hm (hβ i))
  obtain ⟨hl,hk,_,ht⟩ := lcm_denominator hg
  have hu := (hmin _ hl hk).trans ht
  have hu' : (univ : Finset ι).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hu
    exact hp.not_ge hu
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (g i).natDegree) hu'
  refine ⟨i,_,hg i,hu.trans ?_⟩
  simpa [smul_eq_mul] using sum_le_sum hi

end FunctionFieldBourgain
