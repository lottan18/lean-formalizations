import LottTheorems.Simplex.KimRefold

/-! Reverse the order of summation. Here it is the larger member
of the flag which is held fixed. This is used to normalize the
parabolic constant by comparing the two orders for line flags. -/
open Module Matrix SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
open SimplexDensity.LatticeCount MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace LottTheorems.Simplex.Kim.Inside
variable {r s a : ℕ}

abbrev Inner (r s a : ℕ) := {F : KimFlags (r+s) a r // F.val.upper = baseLattice r s}

def move (u : integralP r s) (F : Inner r s a) : Inner r s a :=
  ⟨kimMove u.val F.val, by
    change F.val.val.upper.map (SpecialLinearGroup.toLin' u.val).toLinearMap = _
    rw [F.property,base_invariant]⟩

theorem transit (hr : 0 < a) (F G : Inner r s a) :
    ∃ u : integralP r s, kimMove u.val F.val = G.val := by
  obtain ⟨u,h⟩ := kimMove_transitive hr F.val G.val
  have h1 : F.val.val.upper.map (SpecialLinearGroup.toLin' u).toLinearMap = G.val.val.upper :=
    congrArg (fun W => W.val.upper) h
  rw [F.property,G.property] at h1
  have hp := preserves_span u _ h1
  rw [base_span] at hp
  exact ⟨⟨u,hp⟩,h⟩

def stabilizerHom (F : Inner r s a) : kimStabilizer F.val →* P r s :=
  ((integerCast _).comp (kimStabilizer F.val).subtype).codRestrict _ fun u => by
    have h := preserves_span u.val F.val.val.upper
      (congrArg (fun W : KimFlags (r+s) a r => W.val.upper) u.property)
    rw [F.property,base_span] at h
    exact h

def slab (F : Inner r s a) (H₁ H₂ : ℝ) : Set (P r s) :=
  Subtype.val ⁻¹' kimWindow F.val H₁ H₂

theorem slab_measurable (F : Inner r s a) (H₁ H₂ : ℝ) :
    MeasurableSet (slab F H₁ H₂) :=
  (measurable_kimWindow _ _ _).preimage measurable_subtype_coe

theorem refold (hr : 0 < a) (F : Inner r s a)
    (ν : Measure (P r s)) [ν.IsHaarMeasure] {D : Set (P r s)} (hd : MeasurableSet D)
    (td : transversal (toP r s) D) :
    ∃ E : Set (P r s), MeasurableSet E ∧ transversal (stabilizerHom F) E ∧
      ∀ H₁ H₂ : ℝ, ν (slab F H₁ H₂ ∩ E) =
        ∑' G : Inner r s a, ν (slab G H₁ H₂ ∩ D) := by
  have : BorelSpace (P r s) := inferInstanceAs (BorelSpace (Subtype (· ∈ P r s)))
  have : SecondCountableTopology (P r s) :=
    (show Topology.IsInducing (Subtype.val : P r s → RealSL (r+s)) from
      Topology.IsEmbedding.subtypeVal.isInducing).secondCountableTopology
  choose t ht using transit hr F
  let V (G : Inner r s a) := (fun x => toP r s (t G) * x) ⁻¹' D
  have hv (G) : MeasurableSet (V G) := hd.preimage (by fun_prop)
  have hdj : Pairwise (Function.onFun Disjoint V) := by
    intro G K h
    apply disjoint_left.mpr
    intro x hx hy
    have e : t G = t K := (td x).unique hx hy
    apply h
    apply Subtype.ext
    rw [← ht G,← ht K,e]
  refine ⟨⋃ G, V G,MeasurableSet.iUnion hv,?_,?_⟩
  · intro x
    obtain ⟨u₀,ha,ua⟩ := td x
    let G := move u₀ F
    let z := (t G)⁻¹ * u₀
    have hs : z.val ∈ kimStabilizer F.val := by
      change kimMove ((t G).val⁻¹ * u₀.val) F.val = F.val
      rw [kimMove_mul]
      change kimMove (t G).val⁻¹ G.val = F.val
      rw [← ht G,← kimMove_mul,inv_mul_cancel,kimMove_one]
    refine ⟨⟨z.val,hs⟩,mem_iUnion.mpr ⟨G,?_⟩,?_⟩
    · change toP r s (t G) * (toP r s ((t G)⁻¹ * u₀) * x) ∈ D
      rw [← mul_assoc,← map_mul,mul_inv_cancel_left]
      exact ha
    · intro v h
      obtain ⟨K,hK⟩ := mem_iUnion.mp h
      let w : integralP r s := ⟨v.val,(stabilizerHom F v).property⟩
      change toP r s (t K) * (toP r s w * x) ∈ D at hK
      rw [← mul_assoc,← map_mul] at hK
      have eq := ua _ hK
      have he : G = K := by
        apply Subtype.ext
        change kimMove u₀.val F.val = K.val
        rw [← eq,Subgroup.coe_mul,kimMove_mul,
          show kimMove w.val F.val = F.val from v.property,ht]
      have hw : w = z := by
        change w = (t G)⁻¹ * u₀
        rw [he,← eq,inv_mul_cancel_left]
      exact Subtype.ext (congrArg (fun w : integralP r s => w.val) hw)
  · intro H₁ H₂
    rw [inter_iUnion, measure_iUnion
      (fun i j h => (hdj h).mono inter_subset_right inter_subset_right)
      (fun i => (slab_measurable F H₁ H₂).inter (hv i))]
    apply tsum_congr
    intro G
    rw [← measure_preimage_mul ν (toP r s (t G)) (slab G H₁ H₂ ∩ D),preimage_inter]
    have he : (fun x => toP r s (t G) * x) ⁻¹' slab G H₁ H₂ = slab F H₁ H₂ := by
      have hw := kimWindow_move F.val H₁ H₂ (t G).val
      rw [ht] at hw
      ext x
      change integerCast _ (t G).val * x.val ∈ kimWindow G.val H₁ H₂ ↔
        x.val ∈ kimWindow F.val H₁ H₂
      rw [hw,mem_preimage,inv_mul_cancel_left]
    rw [he]

end LottTheorems.Simplex.Kim.Inside
end
