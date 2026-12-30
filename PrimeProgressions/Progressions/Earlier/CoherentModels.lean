import Progressions.Earlier.PackingDuality
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Coherent finite-test models

The pointwise simplex and its support functional are explicit. Model existence
is proved by geometric Hahn--Banach, not assumed as a dense-model input.
-/

open scoped BigOperators
open Finset Set

namespace PrimeLattice.Coherent

variable {X C T : Type*} [Fintype X] [Fintype C] [Fintype T]

def simplex : Set (X × C → ℝ) :=
  {h | (∀ j, 0 ≤ h j) ∧ ∀ x, ∑ c, h (x, c) ≤ 1}

omit [Fintype X] in
theorem simplex_convex : Convex ℝ (simplex : Set (X × C → ℝ)) := by
  intro h hh g hg a b ha hb hab
  constructor
  · intro j
    exact add_nonneg (mul_nonneg ha (hh.1 j)) (mul_nonneg hb (hg.1 j))
  · intro x
    change (∑ c, (a * h (x, c) + b * g (x, c))) ≤ 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    nlinarith [hh.2 x, hg.2 x]

omit [Fintype X] in
theorem simplex_closed : IsClosed (simplex : Set (X × C → ℝ)) := by
  have heq : (simplex : Set (X × C → ℝ)) =
      (⋂ j, {h | 0 ≤ h j}) ∩ (⋂ x, {h | (∑ c, h (x, c)) ≤ 1}) := by
    ext h
    simp [simplex]
  rw [heq]
  apply IsClosed.inter
  · exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  · exact isClosed_iInter fun x => isClosed_le
      (continuous_finsetSum _ fun c _ => continuous_apply (x, c)) continuous_const

omit [Fintype X] in
theorem simplex_compact : IsCompact (simplex : Set (X × C → ℝ)) := by
  classical
  apply (isCompact_Icc : IsCompact (Set.Icc (0 : X × C → ℝ) 1)).of_isClosed_subset
    simplex_closed
  intro h hh
  refine ⟨hh.1, ?_⟩
  rintro ⟨x, c⟩
  exact (Finset.single_le_sum (f := fun a : C => h (x, a))
    (fun a _ => hh.1 (x, a)) (Finset.mem_univ c)).trans (hh.2 x)

def optionScore (φ : C → X → ℝ) (x : X) : Option C → ℝ
  | none => 0
  | some c => φ c x

noncomputable def maxScore (φ : C → X → ℝ) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (optionScore φ x)

omit [Fintype X] in
theorem maxScore_nonneg (φ : C → X → ℝ) (x : X) : 0 ≤ maxScore φ x := by
  exact Finset.le_sup' (optionScore φ x) (Finset.mem_univ none)

omit [Fintype X] in
theorem le_maxScore (φ : C → X → ℝ) (x : X) (c : C) : φ c x ≤ maxScore φ x := by
  exact Finset.le_sup' (optionScore φ x) (Finset.mem_univ (some c))

omit [Fintype X] in
/-- The simplex support functional is attained by choosing one maximizing color at each point. -/
theorem exists_simplex_maximizer (φ : C → X → ℝ) :
    ∃ h ∈ (simplex : Set (X × C → ℝ)),
      ∀ x, ∑ c, h (x, c) * φ c x = maxScore φ x := by
  classical
  have hw (x : X) : ∃ o : Option C, maxScore φ x = optionScore φ x o := by
    obtain ⟨o, _, ho⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (optionScore φ x)
    exact ⟨o, ho⟩
  choose winner hwinner using hw
  let h : X × C → ℝ := fun j => if winner j.1 = some j.2 then 1 else 0
  refine ⟨h, ⟨?_, ?_⟩, ?_⟩
  · intro j
    dsimp [h]
    split_ifs <;> norm_num
  · intro x
    cases hx : winner x with
    | none => simp [h, hx]
    | some c => simp [h, hx]
  · intro x
    rw [hwinner x]
    cases hx : winner x with
    | none => simp [h, hx, optionScore]
    | some c => simp [h, hx, optionScore]

noncomputable def momentMap (w : X → ℝ) (test : T → X → ℝ) :
    (X × C → ℝ) →ₗ[ℝ] (C × T → ℝ) where
  toFun h j := ∑ x, w x * h (x, j.1) * test j.2 x
  map_add' h g := by
    ext j
    simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r h := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring

def testCombination (test : T → X → ℝ) (β : C × T → ℝ) : C → X → ℝ :=
  fun c x => ∑ t, β (c, t) * test t x

theorem moment_pairing (w : X → ℝ) (test : T → X → ℝ)
    (h : X × C → ℝ) (β : C × T → ℝ) :
    (∑ j, momentMap w test h j * β j) =
      ∑ x, w x * ∑ c, h (x, c) * testCombination test β c x := by
  classical
  change (∑ j, (∑ x, w x * h (x, j.1) * test j.2 x) * β j) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  simp only [testCombination, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro t _
  ring

/--
Finite-test coherent dense modeling. The only substantive hypothesis is the
explicit maximum-correlation inequality, quantified over all coefficient arrays.
The conclusion's pointwise bound is one, independently of the number of colors.
-/
theorem exists_model_of_max_control (w : X → ℝ) (test : T → X → ℝ)
    (obs : C × T → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hcontrol : ∀ β : C × T → ℝ,
      (∑ j, obs j * β j) ≤
        (∑ x, w x * maxScore (testCombination test β) x) + ε * ∑ j, |β j|) :
    ∃ h ∈ (simplex : Set (X × C → ℝ)),
      ∀ j, |obs j - momentMap w test h j| ≤ ε := by
  classical
  let A := momentMap (C := C) w test
  let K := A '' (simplex : Set (X × C → ℝ))
  let lo : C × T → ℝ := fun j => obs j - ε
  let hi : C × T → ℝ := fun j => obs j + ε
  have hKconv : Convex ℝ K := simplex_convex.linear_image A
  have hKcompact : IsCompact K := simplex_compact.image A.continuous_of_finiteDimensional
  by_contra hn
  have hdisj : Disjoint K (Set.Icc lo hi) := by
    rw [Set.disjoint_left]
    rintro _ ⟨h, hh, rfl⟩ hbox
    apply hn
    refine ⟨h, hh, ?_⟩
    intro j
    apply abs_le.mpr
    have hl := hbox.1 j
    have hu := hbox.2 j
    dsimp [lo, hi] at hl hu
    constructor <;> linarith
  obtain ⟨f, u, v, hfu, huv, hvf⟩ :=
    geometric_hahn_banach_compact_closed hKconv hKcompact
      (convex_Icc lo hi) isClosed_Icc hdisj
  let β : C × T → ℝ := fun j => f (Pi.single j 1)
  let corner : C × T → ℝ := fun j => obs j - ε * (if 0 ≤ β j then 1 else -1)
  have hcorner : corner ∈ Set.Icc lo hi := by
    constructor <;> intro j <;> dsimp [corner, lo, hi]
    all_goals split_ifs <;> nlinarith
  obtain ⟨h, hh, hmax⟩ := exists_simplex_maximizer (testCombination test β)
  have hstrict : f (A h) < f corner := by
    have ha := hfu (A h) ⟨h, hh, rfl⟩
    have hb := hvf corner hcorner
    linarith
  have hleft : f (A h) = ∑ x, w x * maxScore (testCombination test β) x := by
    rw [PrimeLattice.Packing.linear_functional_eq_sum]
    change (∑ j, momentMap w test h j * β j) = _
    rw [moment_pairing]
    simp only [hmax]
  have hright : f corner = (∑ j, obs j * β j) - ε * ∑ j, |β j| := by
    rw [PrimeLattice.Packing.linear_functional_eq_sum]
    change (∑ j, corner j * β j) = _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [corner]
    split_ifs with hj
    · rw [abs_of_nonneg hj]
      ring
    · rw [abs_of_neg (lt_of_not_ge hj)]
      ring
  rw [hleft, hright] at hstrict
  have hc := hcontrol β
  linarith

/-- Compactness promotes simultaneous control of every finite test list to all tests. -/
theorem exists_model_of_finite_models {U : Type*}
    (w : X → ℝ) (test : U → X → ℝ) (obs : C × U → ℝ) (ε : ℝ)
    (hfinite : ∀ s : Finset U,
      ∃ h ∈ (simplex : Set (X × C → ℝ)),
        ∀ c t, t ∈ s → |obs (c, t) - ∑ x, w x * h (x, c) * test t x| ≤ ε) :
    ∃ h ∈ (simplex : Set (X × C → ℝ)),
      ∀ c t, |obs (c, t) - ∑ x, w x * h (x, c) * test t x| ≤ ε := by
  classical
  let F : U → Set (X × C → ℝ) := fun t =>
    {h | ∀ c, |obs (c, t) - ∑ x, w x * h (x, c) * test t x| ≤ ε}
  have hclosed (t : U) : IsClosed (F t) := by
    have heq : F t = ⋂ c : C,
        {h | |obs (c, t) - ∑ x, w x * h (x, c) * test t x| ≤ ε} := by
      ext h
      simp [F]
    rw [heq]
    apply isClosed_iInter
    intro c
    apply isClosed_le _ continuous_const
    apply Continuous.abs
    apply Continuous.sub continuous_const
    exact continuous_finsetSum _ fun x _ =>
      (continuous_const.mul (continuous_apply (x, c))).mul continuous_const
  have hnonempty (s : Finset U) :
      ((simplex : Set (X × C → ℝ)) ∩ ⋂ t ∈ s, F t).Nonempty := by
    obtain ⟨h, hh, hm⟩ := hfinite s
    refine ⟨h, hh, ?_⟩
    simp only [Set.mem_iInter]
    intro t ht
    exact fun c => hm c t ht
  obtain ⟨h, hh, hall⟩ := simplex_compact.inter_iInter_nonempty F hclosed hnonempty
  refine ⟨h, hh, ?_⟩
  intro c t
  exact (Set.mem_iInter.mp hall t) c

/-- Coherent modeling for an arbitrary dual-test family, via finite-dimensional separation. -/
theorem exists_model_of_max_control_all_tests {U : Type*}
    (w : X → ℝ) (test : U → X → ℝ) (obs : C × U → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hcontrol : ∀ s : Finset U, ∀ β : C × s → ℝ,
      (∑ j, obs (j.1, j.2) * β j) ≤
        (∑ x, w x * maxScore (testCombination (fun t : s => test t) β) x) +
          ε * ∑ j, |β j|) :
    ∃ h ∈ (simplex : Set (X × C → ℝ)),
      ∀ c t, |obs (c, t) - ∑ x, w x * h (x, c) * test t x| ≤ ε := by
  classical
  apply exists_model_of_finite_models w test obs ε
  intro s
  obtain ⟨h, hh, hm⟩ := exists_model_of_max_control w (fun t : s => test t)
    (fun j : C × s => obs (j.1, j.2)) ε hε (hcontrol s)
  refine ⟨h, hh, ?_⟩
  intro c t ht
  exact hm (c, ⟨t, ht⟩)

end PrimeLattice.Coherent
