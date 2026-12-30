import Progressions.PSZMixRelAvg

open Filter Finset Polynomial MeasureTheory
open scoped Topology RealInnerProductSpace Classical
noncomputable section
namespace Progressions.PSZ.Mix.Rel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {R : Type} [CommRing R] (T : System R μ) {D : ℕ}

/-! Correlations in the polynomial weak-mixing PET step. A linear shift
combines with the matching unshifted factor. A nonlinear shift has its
own index, except at the finitely many exceptional lags. -/

variable (s : Finset R[X]) (f : R[X] → Ω → ℝ) (h : ℕ)
def lagged (p : R[X]) := T.act (p.eval (h:R)) (f p)

def folded (p : R[X]) :=
  if 1 < p.natDegree then f p else f p * lagged T f h p

def both (p : R[X]) :=
  if p ∈ s then folded T f h p else lagged T f h (shift (-(h:R)) p)

theorem fold_pair (hs : proper s D) (n : ℕ) :
    family T s f n * family T s f (h+n) =
      family T s (folded T f h) n *
      ∏ p ∈ nonlinear s, T.act ((shift (h:R) p).eval (n:R)) (lagged T f h p) := by
  let v (p : R[X]) := T.act ((shift (h:R) p).eval (n:R)) (lagged T f h p)
  have ev (p : R[X]) : v p = T.act (p.eval ((h+n:ℕ):R)) (f p) := by
    unfold v lagged
    rw [act_act,shift_eval,sub_add_cancel,Nat.cast_add,add_comm (n:R)]
  have he : (∏ p ∈ nonlinear s, v p) =
      ∏ p ∈ s, if 1 < p.natDegree then v p else 1 := by
    rw [prod_ite,prod_const_one,mul_one]; rfl
  change family T s f n * family T s f (h+n) =
    family T s (folded T f h) n * ∏ p ∈ nonlinear s, v p
  rw [he]
  unfold family
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  rw [← ev p]
  unfold folded
  split
  · rfl
  · rename_i he'
    obtain ⟨hz,hd,_⟩ := hs p hp
    unfold v
    rw [mul_one,map_mul,shift_linear _ (by omega) hz]

theorem paired_family (hs : proper s D) (hd : Disjoint s (extra s h)) (n : ℕ) :
    family T s f n * family T s f (h+n) = family T (paired s h) (both T s f h) n := by
  rw [fold_pair T s f h hs n,family,family,paired,prod_union hd]
  congr 1
  · exact prod_congr rfl (fun p hp => by simp only [both,if_pos hp])
  · have hi : Set.InjOn (shift (h:R)) (nonlinear s : Set R[X]) := by
      intro p hp q hq e
      have he := congrArg (shift (-(h:R))) e
      rwa [shift_inv _ (hs p (mem_filter.mp hp).1).1,shift_inv _ (hs q (mem_filter.mp hq).1).1] at he
    rw [extra,prod_image hi]
    apply prod_congr rfl
    intro p hp
    have hx : shift (h:R) p ∉ s := fun he => disjoint_left.mp hd he (mem_image_of_mem _ hp)
    rw [both,if_neg hx,shift_inv _ (hs p (mem_filter.mp hp).1).1]

theorem reduced_family (b : R[X]) (hb : b ∈ s) (n : ℕ) :
    T.act (-b.eval (n:R)) (family T s f n) = f b *
      family T ((s.erase b).image (fun p => p-b)) (fun q => f (q+b)) n := by
  have hi : Set.InjOn (fun p => p-b) (s.erase b : Set R[X]) :=
    fun _ _ _ _ he => sub_left_injective he
  unfold family
  rw [map_prod,prod_image hi,← mul_prod_erase _ _ hb]
  simp only [act_act,neg_add_cancel,act_zero,sub_add_cancel,eval_sub]
  simp only [sub_eq_neg_add]

lemma both_good (hf : ∀ p, Good μ (f p)) (p : R[X]) : Good μ (both T s f h p) := by
  unfold both folded lagged
  split
  · split
    · exact hf _
    · exact (hf p).mul ((hf p).act T _)
  · exact (hf _).act T _

lemma both_bdd {B : ℝ} (hs : proper s D) (hB : 1 ≤ B) (hf : ∀ p ∈ s, Bdd μ (f p) B)
    (p : R[X]) (hp : p ∈ paired s h) : Bdd μ (both T s f h p) (B^2) := by
  have le : B ≤ B^2 := by nlinarith
  unfold both folded lagged
  split
  · rename_i hp'
    split
    · exact (hf p hp').mono le
    · rw [sq]; exact (hf p hp').mul ((hf p hp').act T _)
  · rename_i hp'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ((mem_union.mp hp).resolve_left hp')
    have hq' := (mem_filter.mp hq).1
    rw [shift_inv _ (hs q hq').1]
    exact ((hf q hq').act T _).mono le

variable [IsProbabilityMeasure μ]

/-- After removing the pivot, the remaining test weight is still a
base function of modulus at most one. -/
theorem compare (hf : ∀ p, Good μ (f p)) {w : ℕ → Ω → ℝ}
    (hw : ∀ n, Weight T (w n)) (b : R[X]) (hb : b ∈ s)
    (ih : Averages T ((s.erase b).image (fun p => p-b))) :
    Tendsto (fun N => av N (fun n => mean μ (w n * family T s f n)) -
      av N (fun n => mean μ (w n * family T s (T.proj ∘ f) n))) atTop (𝓝 0) := by
  let v (n : ℕ) := T.act (-b.eval (n:R)) (w n)
  have hv (n) : Weight T (v n) := (hw n).act _
  have eq (F : R[X] → Ω → ℝ) (hF : ∀ p, Good μ (F p)) (n : ℕ) :
      mean μ (w n * family T s F n) =
        mean μ (F b * (v n * family T ((s.erase b).image (fun p => p-b))
          (fun q => F (q+b)) n)) := by
    rw [← mean_act T (-b.eval (n:R)) ((hw n).good.mul (family_good T hF s n)),
      map_mul,reduced_family T s F b hb,mul_left_comm]
  have hl := ih.scalar (f:=fun q => f (q+b)) (fun q => hf _) hv (hf b)
  simp_rw [eq f hf, eq (T.proj ∘ f) (fun p => (hf p).proj T)]
  exact hl

def model (w : ℕ → Ω → ℝ) (N : ℕ) :=
  av N (fun n => mean μ (w n * w (h+n) * family T (paired s h) (T.proj ∘ both T s f h) n))

theorem compare_lag (hf : ∀ p, Good μ (f p)) {w : ℕ → Ω → ℝ}
    (hw : ∀ n, Weight T (w n)) (hs : proper s D) (hd : Disjoint s (extra s h))
    (b : R[X]) (hb : b ∈ s) (ih : Averages T (reduced s b h)) :
    Tendsto (fun N => lag (fun n => hilb μ (w n * family T s f n)) N h -
      model T s f h w N) atTop (𝓝 0) := by
  have eq (n : ℕ) :
      ⟪hilb μ (w (h+n) * family T s f (h+n)),hilb μ (w n * family T s f n)⟫ =
        mean μ (w n * w (h+n) * family T (paired s h) (both T s f h) n) := by
    rw [hilb_pair ((hw _).good.mul (family_good T hf s (h+n)))
      ((hw _).good.mul (family_good T hf s n)),mul_mul_mul_comm,paired_family T s f h hs hd]
  simp_rw [lag,eq]
  exact compare T _ _ (both_good T s f h hf)
    (fun n => (hw n).mul (hw (h+n))) b (mem_union_left _ hb) ih

end Progressions.PSZ.Mix.Rel
