import Progressions.PSZRelative

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped ENNReal NNReal Topology Classical
noncomputable section
namespace Progressions.PSZ
variable {Ω R W : Type} {b u : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [CommRing R] [CommRing W]

/-! Additive coordinate changes suffice because the variable is evaluated
at a natural number. We also allow the two groups to span a sublattice
of finite index. The common multiplier is absorbed into the step. -/

def pushPoly (f : R →+ W) (p : R[X]) : W[X] :=
  ∑ l ∈ p.support, monomial l (f (p.coeff l))

@[simp] theorem pushPoly_coeff (f : R →+ W) (p : R[X]) (l : ℕ) :
    (pushPoly f p).coeff l = f (p.coeff l) := by
  rw [pushPoly,finsetSum_coeff,Finset.sum_eq_single l,coeff_monomial,if_pos rfl]
  · intro j _ hj
    rw [coeff_monomial,if_neg hj]
  · intro hl
    simp [notMem_support_iff.mp hl]

theorem pushPoly_zero (f : R →+ W) {p : R[X]} (hp : p.eval 0 = 0) :
    (pushPoly f p).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero,pushPoly_coeff,coeff_zero_eq_eval_zero,hp,map_zero]

theorem pushPoly_eval (f : R →+ W) (p : R[X]) (n : ℕ) :
    (pushPoly f p).eval (n:W) = f (p.eval (n:R)) := by
  rw [pushPoly,eval_finsetSum,eval_eq_sum (p:=p),sum_def,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_monomial,mul_comm,← Nat.cast_pow,← nsmul_eq_mul,
    mul_comm (p.coeff j),← Nat.cast_pow,← nsmul_eq_mul,map_nsmul]

/-- Coefficient of degree j is multiplied by k^(j−1). -/
def divideStep (k : ℕ) (p : R[X]) : R[X] :=
  ∑ l ∈ p.support, monomial l ((k:R)^(l-1) * p.coeff l)

theorem divideStep_zero (k : ℕ) {p : R[X]} (hp : p.eval 0 = 0) :
    (divideStep k p).eval 0 = 0 := by
  rw [divideStep,eval_finsetSum]
  apply Finset.sum_eq_zero
  intro l hl
  have hl' : l ≠ 0 := by
    rintro rfl
    exact mem_support_iff.mp hl ((coeff_zero_eq_eval_zero p).trans hp)
  rw [eval_monomial,zero_pow hl',mul_zero]

theorem divideStep_eval (k n : ℕ) {p : R[X]} (hp : p.eval 0 = 0) :
    k • (divideStep k p).eval (n:R) = p.eval ((n*k:ℕ):R) := by
  rw [divideStep,eval_finsetSum,eval_eq_sum (p:=p),sum_def,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  cases l with
  | zero => exact (mem_support_iff.mp hl ((coeff_zero_eq_eval_zero p).trans hp)).elim
  | succ j =>
    rw [eval_monomial,nsmul_eq_mul,Nat.cast_mul,Nat.succ_sub_one]
    ring

structure Split (R W : Type) [CommRing R] [CommRing W] where
  c : R →+ R
  w : R →+ R
  i : W →+ R
  proj : R →+ W
  sect : W →+ R
  right : ∀ z, proj (sect z) = z
  weak : ∀ x, w x = i (proj x)
  k : ℕ
  pos : 0 < k
  span : ∀ x, c x + w x = k • x

namespace Split
variable (L : Split R W)
def normPoly (p : R[X]) := pushPoly L.sect (pushPoly L.proj p)

theorem proj_normPoly (p : R[X]) :
    pushPoly L.proj (L.normPoly p) = pushPoly L.proj p := by
  ext l
  simp [normPoly,L.right]

theorem normPoly_eval (p : R[X]) (n : ℕ) :
    L.w ((L.normPoly p).eval (n:R)) = L.w (p.eval (n:R)) := by
  simp [normPoly,pushPoly_eval,L.weak,L.right]

theorem proj_inj {I : Type} {Q : I → R[X]} (hi : Function.Injective Q)
    (hr : ∀ i, Q i ∈ Set.range L.normPoly) :
    Function.Injective (fun i => pushPoly L.proj (Q i)) := by
  intro i j hij
  apply hi
  obtain ⟨p,hp⟩ := hr i
  obtain ⟨q,hq⟩ := hr j
  dsimp only at hij
  rw [← hp,← hq,proj_normPoly,proj_normPoly] at hij
  rw [← hp,← hq,normPoly,normPoly,hij]

end Split


namespace System
variable (S : System R μ)

def onPair (hu : S.Stable u) (c w : R →+ R) :
    @Relative.Action R _ Ω u (μ.trim hu.1) :=
  (S.restrict hu).pair (m:=u) c w

omit [IsProbabilityMeasure μ] in
lemma hit_real (hu : S.Stable u) {I : Type} [Fintype I] {A : Set Ω}
    (hA : MeasurableSet[u] A) (v : I → R) :
    (μ.trim hu.1).real (S.hit A v) = μ.real (S.hit A v) :=
  real_trim hu.1 (S.hit_measurable hu hA v)

omit [IsProbabilityMeasure μ] in
lemma sz_pair (hb : S.SZP b) (c w : R →+ R) :
    @Relative.SZ R _ Ω b _ (S.onPair hb.1 c w) := by
  intro A hA hpos I hI P Q hP hQ
  rw [real_trim hb.1.1 hA] at hpos
  let U := fun i => pushPoly c (P i) + pushPoly w (Q i)
  have hU (i : I) : (U i).eval 0 = 0 := by
    rw [show U i = _ from rfl,eval_add,pushPoly_zero _ (hP i),pushPoly_zero _ (hQ i),zero_add]
  have he (n : ℕ) : @Relative.returns R _ I Ω b _ (S.onPair hb.1 c w) A P Q n =
      S.hit A (fun i => (U i).eval (n:R)) := by
    simp only [U,eval_add,pushPoly_eval]
    rfl
  simp_rw [he,S.hit_real hb.1 hA]
  exact hb.2 _ hA hpos _ U hU

omit [IsProbabilityMeasure μ] in
lemma szp_of_pair (hu : S.Stable u) (L : Split R W)
    (hs : @Relative.SZ R _ Ω u _ (S.onPair hu L.c L.w)) :
    S.SZP u := by
  refine ⟨hu,?_⟩
  intro A hA hpos I hI P hP
  let Q := fun i => divideStep L.k (P i)
  have hz i : (Q i).eval 0 = 0 := divideStep_zero L.k (hP i)
  rw [← real_trim hu.1 hA] at hpos
  apply (hs _ hA hpos _ Q Q hz hz).dilate (fun _ => measureReal_nonneg)
    (fun _ : Unit => L.k) (fun _ => L.pos)
  intro n
  have he : @Relative.returns R _ I Ω u _ (S.onPair hu L.c L.w) A Q Q n =
      S.hit A (fun i => (P i).eval ((n*L.k:ℕ):R)) := by
    apply congrArg Set.iInter
    funext i
    change S.move (L.c ((Q i).eval (n:R)) + L.w ((Q i).eval (n:R))) ⁻¹' A = _
    rw [L.span,show Q i = _ from rfl,divideStep_eval _ _ (hP i)]
  rw [he,S.hit_real hu hA]
  simp

variable [Countable R] [StandardBorelSpace Ω] [IsAddTorsionFree W]

/-- Polynomial recurrence passes through a primitive extension. Here
the weak hypothesis is only a single-direction correlation estimate.
The ambient action need not be ergodic. -/
theorem primitive (hb : S.SZP b) (hu : S.Stable u) (h : b ≤ u)
    (L : Split R W)
    (hc : @Relative.Fibres.Compact R _ Ω Ω u b _ _ _ _ (S.fibres hb.1 hu L.c L.w))
    (hw : ∀ g, g ≠ 0 → S.MixingAlong b u (L.i g)) :
    S.SZP u := by
  apply S.szp_of_pair hu L
  apply @Relative.Fibres.sz_normalize R _ Ω Ω u b _ _ _ _ (S.fibres hb.1 hu L.c L.w)
    _ _ _ hc (S.sz_pair hb L.c L.w) L.normPoly
  · intro p hp
    exact pushPoly_zero _ (pushPoly_zero _ hp)
  · intro p n
    change S.move (L.c 0 + L.w (p.eval (n:R))) =
      S.move (L.c 0 + L.w ((L.normPoly p).eval (n:R)))
    rw [L.normPoly_eval]
  · intro I hI Q hi hr hz A hA
    apply S.fibre_mixing hb.1 hu h L.c L.w L.i hw Q (fun j => pushPoly L.proj (Q j))
      _ (L.proj_inj hi hr) (fun j => pushPoly_zero _ (hz j)) A hA
    intro j n
    rw [pushPoly_eval,L.weak]

end System
end Progressions.PSZ

