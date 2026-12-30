import LottTheorems.Simplex.DirectGram

/-! Choosing the shortest primitive extension in a projected lattice. -/
namespace LottTheorems.Simplex
open SimplexDensity.LatticeGeometry Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000

theorem directAdjoin_span {n : ℕ} (L : DirectLattice n) (x : Fin n → ℤ) :
    realSpan (directAdjoin L x) =
      realSpan L ⊔ Submodule.span ℝ {integerEmbedding n x} := by
  let b := Module.finBasis ℤ L
  let v := fun i => (b i).val
  let w := Sum.elim v (fun _ : Unit => x)
  have hv : Submodule.span ℤ (Set.range v) = L := span_basis_subtype L b
  have hw : Submodule.span ℤ (Set.range w) = directAdjoin L x := by
    simp only [w,Set.Sum.elim_range,Submodule.span_union,hv,Set.range_const,directAdjoin]
  have he : integerEmbedding n ∘ w =
      Sum.elim (integerEmbedding n ∘ v) (fun _ : Unit => integerEmbedding n x) := by
    funext i; cases i <;> rfl
  rw [← hw,realSpan_integerSpan,he,Set.Sum.elim_range,Submodule.span_union,Set.range_const,
    ← realSpan_integerSpan,hv]

theorem directPrimitive_rank_eq {n : ℕ} {L P : DirectLattice n} (hl : IsPrimitive L)
    (hp : IsPrimitive P) (hle : L ≤ P) (hr : finrank ℤ L = finrank ℤ P) : L = P := by
  have he := Submodule.eq_of_le_of_finrank_eq (realSpan_mono hle)
    (by rw [realSpan_rank_eq,realSpan_rank_eq,hr])
  exact hl.trans ((congrArg integerPoints he).trans hp.symm)

theorem directStep_exists {n : ℕ} {L U : DirectLattice n} (hl : IsPrimitive L)
    (hle : L ≤ U) (hr : finrank ℤ U = finrank ℤ L+1) : DirectStep L U := by
  let Q := U ⧸ L.comap U.subtype
  let _ := primitive_inner_quotient_torsionFree L U hl
  let b := finBasisOfFinrankEq ℤ Q (by
    rw [primitive_inner_quotient_finrank L U hle,hr]
    omega : finrank ℤ Q = 1)
  let π := (L.comap U.subtype).mkQ
  obtain ⟨x,hx⟩ := (L.comap U.subtype).mkQ_surjective (b 0)
  change π x = b 0 at hx
  have hne : b 0 ≠ 0 := b.ne_zero _
  have hm : x.val ∉ L := by
    intro h
    apply hne
    rw [← hx]
    exact (Submodule.Quotient.mk_eq_zero _).mpr h
  refine ⟨x.val, le_antisymm ?_ ?_,fun h => hm (hl.symm ▸ (show x.val ∈ integerPoints (realSpan L) from h))⟩
  · intro y hy
    let y' := (⟨y,hy⟩ : U)
    let t := b.repr (π y') 0
    have ht : t • b 0 = π y' := by simpa [t] using b.sum_repr (π y')
    have hy' : y' - t • x ∈ L.comap U.subtype := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change π (y' - t • x) = 0
      rw [map_sub,map_smul,hx,ht,sub_self]
    exact Submodule.mem_sup.mpr ⟨y - t • x.val, hy',t • x.val,
      Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _),sub_add_cancel _ _⟩
  · exact sup_le hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x.property))

theorem direct_sat_extension {n : ℕ} {L P : DirectLattice n} (hl : IsPrimitive L)
    (hp : IsPrimitive P) (hle : L ≤ P) (x : Fin n → ℤ) (hx : x ∈ P)
    (hn : integerEmbedding n x ∉ realSpan L) :
    ∃ U : DirectLattice n, L ≤ U ∧ U ≤ P ∧ IsPrimitive U ∧
      finrank ℤ U = finrank ℤ L+1 ∧ DirectStep L U ∧ latticeDet U ≤ latticeDet (directAdjoin L x) := by
  let V := directAdjoin L x
  let U := integerPoints (realSpan V)
  have hv : V ≤ P := sup_le hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  have hu : V ≤ U := fun y hy => Submodule.subset_span ⟨y,hy,rfl⟩
  have hue : realSpan V = realSpan U :=
    le_antisymm (realSpan_mono hu) (realSpan_integerPoints_le _)
  have hle' : L ≤ U := le_trans (show L ≤ V from le_sup_left) hu
  have hr : finrank ℤ U = finrank ℤ L+1 := by
    rw [← realSpan_rank_eq,← hue,directAdjoin_span,Submodule.finrank_sup_span_singleton hn,
      realSpan_rank_eq]
  refine ⟨U,hle',le_trans (integerPoints_mono (realSpan_mono hv)) hp.ge,
    integerPoints_primitive _,hr,directStep_exists hl hle' hr,
    latticeDet_antitone_of_span_eq hu hue⟩

theorem direct_shortest {n : ℕ} {L P : DirectLattice n} (hl : IsPrimitive L)
    (hp : IsPrimitive P) (hle : L ≤ P) (hr : finrank ℤ L < finrank ℤ P) :
    ∃ U : DirectLattice n, L ≤ U ∧ U ≤ P ∧ IsPrimitive U ∧
      finrank ℤ U = finrank ℤ L+1 ∧ DirectStep L U ∧
      ∀ x ∈ P, integerEmbedding n x ∉ realSpan L →
        latticeDet U ≤ latticeDet L * ‖directPerp L x‖ := by
  have hx : ∃ x ∈ P, integerEmbedding n x ∉ realSpan L := by
    by_contra! hn
    have he : P ≤ L := fun x h => (show integerPoints (realSpan L) ≤ L from hl.ge) (hn x h)
    exact hr.ne (by rw [le_antisymm hle he])
  let W (m : ℕ) := ∃ x ∈ P, integerEmbedding n x ∉ realSpan L ∧
    latticeDet (directAdjoin L x)^2 = (m:ℝ)
  have hdet (x : Fin n → ℤ) : ∃ m : ℕ, latticeDet (directAdjoin L x)^2 = (m:ℝ) := by
    obtain ⟨z,hz⟩ := latticeDet_sq_is_integer (directAdjoin L x)
    have h₀ : (0:ℝ) ≤ z := hz ▸ sq_nonneg _
    exact ⟨z.toNat,hz.trans (by exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast h₀ : 0 ≤ z)).symm)⟩
  have hw : ∃ m, W m := by
    obtain ⟨x,hxp,hxn⟩ := hx
    obtain ⟨m,hm⟩ := hdet x
    exact ⟨m,x,hxp,hxn,hm⟩
  obtain ⟨x,hxp,hxn,hxm⟩ := Nat.find_spec hw
  obtain ⟨U,hlu,hup,hu,hur,hs,hd⟩ := direct_sat_extension hl hp hle x hxp hxn
  refine ⟨U,hlu,hup,hu,hur,hs,fun y hy hn => hd.trans ?_⟩
  rw [← directAdjoin_det L y hn]
  apply (sq_le_sq₀ (latticeDet_nonneg _) (latticeDet_nonneg _)).mp
  obtain ⟨m,hm⟩ := hdet y
  rw [hxm,hm]
  exact Nat.cast_le.mpr (Nat.find_min' hw ⟨y,hy,hn,hm⟩)

end
end LottTheorems.Simplex
