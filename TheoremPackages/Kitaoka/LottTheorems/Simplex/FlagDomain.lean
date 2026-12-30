import LottTheorems.Simplex.KimCounting
import Mathlib.Topology.Compactness.Lindelof

/-! Measurable fundamental domains for the left action of the integer
special linear group. First construct a countable cover by open slices.
Keep a point of a slice only when the orbit misses all earlier slices.
No finite covolume or flag-counting theorem is used here. -/
namespace LottTheorems.Simplex
open MeasureTheory Set Topology Filter SimplexDensity.UnimodularSpace
open scoped ENNReal
noncomputable section

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) [DiscreteTopology Γ]

private theorem small_slice (x : G) :
    ∃ U : Set G, IsOpen U ∧ x ∈ U ∧
      ∀ (z : G) (a b : Γ), a • z ∈ U → b • z ∈ U → a = b := by
  obtain ⟨V,hV,hVΓ⟩ := (isOpen_induced_iff (f := (Subtype.val : Γ → G))).mp
    (isOpen_discrete ({1} : Set Γ))
  have hone : (1 : G) ∈ V := by
    change (1 : Γ) ∈ Subtype.val ⁻¹' V
    rw [hVΓ]
    exact mem_singleton _
  let W := (fun p : G × G => p.1 / p.2) ⁻¹' V
  have hw : IsOpen W := hV.preimage ((continuous_fst.div' continuous_snd : Continuous (fun p : G × G => p.1 / p.2)))
  obtain ⟨U,T,hU,hT,hx,ht,hsub⟩ := isOpen_prod_iff.mp hw x x
    (show x / x ∈ V by simpa using hone)
  refine ⟨U ∩ T,hU.inter hT,⟨hx,ht⟩,?_⟩
  intro z a b ha hb
  have hg : ((a:G) * z) / ((b:G) * z) ∈ V := hsub (show (a • z, b • z) ∈ U ×ˢ T from ⟨ha.1,hb.2⟩)
  have he : a / b ∈ (Subtype.val : Γ → G) ⁻¹' V := by
    change ((a:G)/(b:G)) ∈ V
    simpa only [div_eq_mul_inv,mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using hg
  rw [hVΓ,mem_singleton_iff] at he
  exact div_eq_one.mp he

/-- This gives a Borel transversal, with exactly one representative per
orbit. The domain works simultaneously for every measure. -/
theorem borel_transversal [SecondCountableTopology G] [Countable Γ]
    [MeasurableSpace G] [BorelSpace G] :
    ∃ D : Set G, MeasurableSet D ∧ ∀ x : G, ∃! a : Γ, a • x ∈ D := by
  classical
  choose U ho hm hu using small_slice Γ
  obtain ⟨k,hk⟩ := eq_open_union_nat U ho
  let seen (n : ℕ) := ⋃ a : Γ, (fun x : G => a • x) ⁻¹' U (k n)
  have seen_open (n : ℕ) : IsOpen (seen n) := isOpen_iUnion (fun a =>
    (ho _).preimage (continuous_const.mul continuous_id : Continuous (fun x : G => (a:G)*x)))
  have see (x : G) : ∃ n, ∃ a : Γ, a • x ∈ U (k n) := by
    have hx : x ∈ ⋃ n, U (k n) := by rw [hk]; exact mem_iUnion.mpr ⟨x,hm x⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact ⟨n,1,by simpa using hn⟩
  let D := ⋃ n, U (k n) \ ⋃ j < n, seen j
  refine ⟨D, MeasurableSet.iUnion (fun n => (ho _).measurableSet.diff
    (isOpen_iUnion (fun j => isOpen_iUnion (fun _ => seen_open j))).measurableSet), ?_⟩
  intro x
  let n := Nat.find (see x)
  obtain ⟨a,ha⟩ := Nat.find_spec (see x)
  refine ⟨a, mem_iUnion.mpr ⟨n, ha, ?_⟩, ?_⟩
  · intro he
    obtain ⟨j,hj⟩ := mem_iUnion.mp he
    obtain ⟨hjn,hs⟩ := mem_iUnion.mp hj
    obtain ⟨b,hb⟩ := mem_iUnion.mp hs
    exact Nat.find_min (see x) hjn ⟨b*a, by rw [mul_smul]; exact hb⟩
  · intro b hb
    obtain ⟨m,hm₁,hm₂⟩ := mem_iUnion.mp hb
    have hl : n ≤ m := Nat.find_min' (see x) ⟨b,hm₁⟩
    have hm' : m ≤ n := le_of_not_gt (fun h => hm₂ <| mem_iUnion.mpr
      ⟨n,mem_iUnion.mpr ⟨h,mem_iUnion.mpr ⟨a*b⁻¹,by
        change (a*b⁻¹) • (b • x) ∈ U (k n)
        rw [mul_smul,inv_smul_smul]
        exact ha⟩⟩⟩)
    rw [le_antisymm hm' hl] at hm₁
    exact hu (k n) x b a hm₁ ha
end

theorem exists_flag_domain (n : ℕ) :
    ∃ D : Set (RealSL n), MeasurableSet D ∧
      IsFundamentalDomain (integerSubgroup n) D (haarMeasure n) ∧ 0 < haarMeasure n D := by
  obtain ⟨D,hm,hd⟩ := borel_transversal (integerSubgroup n)
  have h : IsFundamentalDomain (integerSubgroup n) D (haarMeasure n) :=
    IsFundamentalDomain.mk' hm.nullMeasurableSet hd
  have hν : haarMeasure n ≠ 0 := by
    intro hz
    have hp := isOpen_univ.measure_pos (haarMeasure n) univ_nonempty
    simp [hz] at hp
  exact ⟨D,hm,h, pos_iff_ne_zero.mpr (h.measure_ne_zero hν)⟩
end
end LottTheorems.Simplex
