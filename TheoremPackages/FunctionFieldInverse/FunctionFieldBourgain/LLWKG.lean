import FunctionFieldBourgain.LLWFactors

/-! # Lê–Liu–Wooley Lemma 2.4, root indices
Index solutions of x^k=a separately at each irreducible l dividing g.
The derivative k x^(k−1) is a unit at every l for the residues considered,
so uniqueness of the lift holds simultaneously at all prime powers in g. -/
noncomputable section
namespace FunctionFieldBourgain.LLWProof
open Polynomial Finset
open scoped Classical
variable {F : Type*} [Field F] {g l u v : F[X]} {k p : ℕ}

theorem enumerate_roots (E : Type*) [Field E] (hk : 0 < k) :
    ∃ label : E → E → Fin k, ∀ a u v : E, u^k=a → v^k=a →
      label a u = label a v → u = v := by
  let S (a : E) := (X^k-C a).roots.toFinset
  have hc (a : E) : (S a).card ≤ k := (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans_eq natDegree_X_pow_sub_C)
  have hs (a x : E) (hx : x^k = a) : x ∈ S a := by
    dsimp only [S]
    rw [Multiset.mem_toFinset,mem_roots (X_pow_sub_C_ne_zero hk a)]
    simp [IsRoot,hx]
  refine ⟨fun a x => if h : x ∈ S a then Fin.castLE (hc a)
    ((S a).equivFin ⟨x,h⟩) else ⟨0,hk⟩,?_⟩
  intro a u v hu hv he
  dsimp only at he
  rw [dif_pos (hs a u hu),dif_pos (hs a v hv)] at he
  exact congrArg Subtype.val ((S a).equivFin.injective (Fin.castLE_injective _ he))

theorem single_label (hk : 0 < k) (hl : Irreducible l) :
    ∃ c : F[X] → Fin k, ∀ u v, l ∣ u^k-v^k → c u = c v → l ∣ u-v := by
  let : Fact (Irreducible l) := ⟨hl⟩
  obtain ⟨label,h⟩ := enumerate_roots (AdjoinRoot l) hk
  refine ⟨fun u => label ((AdjoinRoot.mk l u)^k) (AdjoinRoot.mk l u),?_⟩
  intro u v hd he
  have ha := AdjoinRoot.mk_eq_mk.mpr hd
  rw [map_pow,map_pow] at ha
  dsimp only at he
  rw [ha] at he
  exact AdjoinRoot.mk_eq_mk.mp (h _ _ _ ha rfl he)

theorem hensel_unit [CharP F p] (hk : ¬p ∣ k) (hl : Irreducible l)
    (hu : IsCoprime u l) (hd : l ∣ u-v) :
    ¬ l ∣ ∑ j ∈ range k, u^j * v^(k-1-j) := by
  let : Fact (Irreducible l) := ⟨hl⟩
  have hu' : AdjoinRoot.mk l u ≠ 0 := AdjoinRoot.mk_eq_zero.not.mpr
    (hl.coprime_iff_not_dvd.mp hu.symm)
  have hk' : (k:AdjoinRoot l) ≠ 0 := by
    rw [← map_natCast (AdjoinRoot.of l)]
    exact (map_ne_zero_iff _ (AdjoinRoot.of l).injective).mpr
      ((CharP.cast_eq_zero_iff F p k).not.mpr hk)
  rw [← AdjoinRoot.mk_eq_zero,map_sum]
  have ht (j) (hj : j ∈ range k) :
      AdjoinRoot.mk l (u^j * v^(k-1-j)) = AdjoinRoot.mk l u ^ (k-1) := by
    rw [mem_range] at hj
    rw [map_mul,map_pow,map_pow,← AdjoinRoot.mk_eq_mk.mpr hd,← pow_add,
      show j+(k-1-j) = k-1 by omega]
  rw [sum_eq_card_nsmul ht,card_range,nsmul_eq_mul]
  exact mul_ne_zero hk' (pow_ne_zero _ hu')

theorem hensel_unique [CharP F p] (hk : ¬p ∣ k) (hg : g ≠ 0)
    (hu : IsCoprime u g) (hd : g ∣ u^k-v^k)
    (he : ∀ l ∈ factors g, l ∣ u-v) : g ∣ u-v := by
  have hc : IsCoprime g (∑ j ∈ range k, u^j * v^(k-1-j)) := by
    apply isCoprime_of_irreducible_dvd (fun h => hg h.1)
    intro l hl hl'
    have hm : normalize l ∈ factors g := (mem_factors hg).mpr
      ⟨(associated_normalize l).irreducible hl,monic_normalize hl.ne_zero,
        normalize_dvd_iff.mpr hl'⟩
    exact hensel_unit hk hl (hu.of_isCoprime_of_dvd_right hl')
      (normalize_dvd_iff.mp (he _ hm))
  rw [← geom_sum₂_mul] at hd
  exact hc.dvd_of_dvd_mul_left hd

/-- The CRT tuple of local indices gives at most k^ω(g) classes. -/
theorem root_partition [CharP F p] (hk : ¬p ∣ k) (hg : g ≠ 0)
    (A : Finset F[X]) (hA : ∀ l ∈ A, IsCoprime l g) :
    ∃ c : F[X] → ℕ, (∀ l ∈ A, c l ∈ range (k^(factors g).card)) ∧
      ∀ a ∈ range (k^(factors g).card), KG k g (A.filter (fun l => c l = a)) := by
  have hk' := Nat.pos_of_ne_zero (show k ≠ 0 from fun h => hk (h.symm ▸ dvd_zero p))
  choose f hf using fun l : ↥(factors g) =>
    single_label hk' ((mem_factors hg).mp l.2).1
  let e : (↥(factors g) → Fin k) ≃ Fin (k^(factors g).card) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe])
  let c (x : F[X]) := e (fun l => f l x)
  refine ⟨fun x => (c x).val,fun l _ => mem_range.mpr (c l).isLt,?_⟩
  intro a _ u hu v hv
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  have he : c u = c v := Fin.ext (hu'.trans (mem_filter.mp hv).2.symm)
  constructor
  · intro hd
    apply hensel_unique hk hg (hA u hu) hd
    intro l hl
    exact hf ⟨l,hl⟩ u v (((mem_factors hg).mp hl).2.2.trans hd)
      (congrFun (e.injective he) ⟨l,hl⟩)
  · intro hd
    rw [← geom_sum₂_mul]
    exact dvd_mul_of_dvd_right hd _

end FunctionFieldBourgain.LLWProof
