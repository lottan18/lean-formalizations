import LottTheorems.Simplex.KimClassification
import LottTheorems.Simplex.KimInside

/-! Sublattices inside the standard first block. -/
open Module SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
open SimplexDensity.LatticeCount
noncomputable section
namespace LottTheorems.Simplex.Kim.Inside
variable {r s a : ℕ}

def front (r s : ℕ) : (Fin r → ℤ) →ₗ[ℤ] (Fin (r+s) → ℤ) :=
  (splitVec r s ℤ).symm.toLinearMap.comp (LinearMap.inl ℤ (Fin r → ℤ) (Fin s → ℤ))

def frontReal (r s : ℕ) : Ambient r →ₗ[ℝ] Ambient (r+s) :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp <|
    (splitVec r s ℝ).symm.toLinearMap.comp <|
      (LinearMap.inl ℝ (Fin r → ℝ) (Fin s → ℝ)).comp
        (WithLp.linearEquiv 2 ℝ _).toLinearMap

def frontProj (r s : ℕ) : Ambient (r+s) →ₗ[ℝ] Ambient r :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp <|
    (LinearMap.fst ℝ (Fin r → ℝ) (Fin s → ℝ)).comp <|
      (splitVec r s ℝ).toLinearMap.comp (WithLp.linearEquiv 2 ℝ _).toLinearMap

theorem split_front (x : Fin r → ℤ) : splitVec r s ℤ (front r s x) = (x,0) :=
  (splitVec r s ℤ).apply_symm_apply _

theorem front_inj (r s : ℕ) : Function.Injective (front r s) := by
  intro x y h
  have he := congrArg (splitVec r s ℤ) h
  rw [split_front,split_front] at he
  exact congrArg Prod.fst he

theorem front_range (r s : ℕ) : LinearMap.range (front r s) = baseLattice r s := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change (splitVec r s ℤ (front r s y)).2 = 0
    rw [split_front]
  · intro hx
    change (splitVec r s ℤ x).2 = 0 at hx
    refine ⟨(splitVec r s ℤ x).1,(splitVec r s ℤ).injective ?_⟩
    rw [split_front,← hx]

theorem front_embedding (x : Fin r → ℤ) :
    frontReal r s (integerEmbedding r x) = integerEmbedding (r+s) (front r s x) := by
  let w := WithLp.ofLp (integerEmbedding r x)
  change WithLp.toLp 2 ((splitVec r s ℝ).symm (w,0)) = integerEmbedding (r+s) _
  apply (WithLp.linearEquiv 2 ℝ (Fin (r+s) → ℝ)).injective
  apply (splitVec r s ℝ).injective
  change (splitVec r s ℝ) ((splitVec r s ℝ).symm (w,0)) = _
  rw [LinearEquiv.apply_symm_apply]
  have he := split_front (s:=s) x
  apply Prod.ext
  · ext i
    change (x i : ℝ) = (front r s x (Fin.castAdd s i) : ℝ)
    have hi : front r s x (Fin.castAdd s i) = x i := congrArg (fun z => z.1 i) he
    rw [hi]
  · ext j
    change 0 = (front r s x (Fin.natAdd r j) : ℝ)
    have hj : front r s x (Fin.natAdd r j) = 0 := congrArg (fun z => z.2 j) he
    rw [hj,Int.cast_zero]

theorem proj_front (x : Fin r → ℤ) :
    frontProj r s (integerEmbedding _ (front r s x)) = integerEmbedding r x := by
  rw [← front_embedding]
  let w := WithLp.ofLp (integerEmbedding r x)
  change WithLp.toLp 2 ((splitVec r s ℝ ((splitVec r s ℝ).symm (w,0))).1) = _
  rw [LinearEquiv.apply_symm_apply]

theorem front_primitive (s : ℕ) {B : Submodule ℤ (Fin r → ℤ)} (hb : IsPrimitive B) :
    IsPrimitive (B.map (front r s)) := by
  have he : B.map (front r s) =
      integerPoints (plane r s ⊓ (realSpan B).comap (frontProj r s)) := by
    ext x
    have h : integerEmbedding _ x ∈ plane r s ↔ x ∈ LinearMap.range (front r s) := by
      rw [front_range,base_eq,mem_integerPoints]
    rw [mem_integerPoints,Submodule.mem_inf,h]
    constructor
    · rintro ⟨v,hv,rfl⟩
      refine ⟨⟨v,rfl⟩,?_⟩
      rw [Submodule.mem_comap,proj_front,← mem_integerPoints,← show B = _ from hb]
      exact hv
    · rintro ⟨⟨v,rfl⟩,hv⟩
      rw [Submodule.mem_comap,proj_front,← mem_integerPoints,← show B = _ from hb] at hv
      exact ⟨v,hv,rfl⟩
  rw [he]
  exact integerPoints_primitive _

theorem proj_primitive {L : Submodule ℤ (Fin (r+s) → ℤ)} (hl : IsPrimitive L) :
    IsPrimitive (L.comap (front r s)) := by
  have he : L.comap (front r s) = integerPoints ((realSpan L).comap (frontReal r s)) := by
    ext x
    rw [mem_integerPoints,Submodule.mem_comap,Submodule.mem_comap,front_embedding,
      ← mem_integerPoints,← show L = _ from hl]
  rw [he]
  exact integerPoints_primitive _

end LottTheorems.Simplex.Kim.Inside
end
