import Progressions.PSZMixRelSystem

open Filter Finset Polynomial MeasureTheory
open scoped Topology RealInnerProductSpace Classical
noncomputable section
namespace Progressions.PSZ.Mix.Rel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {R : Type} [CommRing R] (T : System R μ)
  {s : Finset R[X]} {f : R[X] → Ω → ℝ} {g u v : Ω → ℝ}

def family (s : Finset R[X]) (f : R[X] → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  ∏ p ∈ s, T.act (p.eval (n:R)) (f p)

lemma family_good (hf : ∀ p, Good μ (f p)) (s : Finset R[X]) (n : ℕ) :
    Good μ (family T s f n) :=
  Good.prod (fun p _ => (hf p).act T _)

lemma family_bdd {C : ℝ} (hf : ∀ p ∈ s, Bdd μ (f p) C) (n : ℕ) :
    Bdd μ (family T s f n) (C ^ s.card) :=
  Bdd.prod (fun p hp => (hf p hp).act T _)

lemma family_base (hf : ∀ p, Measurable[T.base] (f p)) (s : Finset R[X]) (n : ℕ) :
    Measurable[T.base] (family T s f n) := by
  unfold family
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact measurable_const
  | @insert p s hp ih =>
    rw [prod_insert hp]
    exact ((hf p).comp (T.stable _)).mul ih

/-- A test function on the base, bounded in absolute value by one. -/
def Weight (u : Ω → ℝ) := Measurable[T.base] u ∧ Bdd μ u 1

variable {T}

lemma Weight.good (h : Weight T u) : Good μ u := ⟨h.1.mono T.le le_rfl,1,le_rfl,h.2⟩

lemma Weight.mul (h : Weight T u) (k : Weight T v) : Weight T (u*v) := by
  exact ⟨h.1.mul k.1,by simpa only [one_mul] using h.2.mul k.2⟩

lemma Weight.act (h : Weight T u) (r : R) : Weight T (T.act r u) :=
  ⟨h.1.comp (T.stable r),h.2.act T r⟩

lemma Weight.one : Weight T (1 : Ω → ℝ) :=
  ⟨measurable_const, Eventually.of_forall fun _ => by simp⟩

variable (T)

/-- Relative weak mixing for a single centered observable at a time. -/
def WeakMix : Prop :=
  ∀ r : R, r ≠ 0 → ∀ u : Ω → ℝ, Good μ u → T.proj u =ᵐ[μ] 0 →
    Tendsto (fun H => av H (fun h => l1 μ (T.proj (u * T.act (h • r) u)))) atTop (𝓝 0)

/-- The base weight can vary with the summation index. -/
def Centered (s : Finset R[X]) : Prop :=
  ∀ (f : R[X] → Ω → ℝ), (∀ p, Good μ (f p)) →
    ∀ p ∈ s, T.proj (f p) =ᵐ[μ] 0 →
    ∀ w : ℕ → Ω → ℝ, (∀ n, Weight T (w n)) →
      Tendsto (fun N => av N (fun n => hilb μ (w n * family T s f n))) atTop (𝓝 0)

def Averages (s : Finset R[X]) : Prop :=
  ∀ (f : R[X] → Ω → ℝ), (∀ p, Good μ (f p)) →
    ∀ w : ℕ → Ω → ℝ, (∀ n, Weight T (w n)) →
      Tendsto (fun N => av N (fun n => hilb μ (w n * family T s f n)) -
        av N (fun n => hilb μ (w n * family T s (T.proj ∘ f) n))) atTop (𝓝 0)

private theorem update_sub (s : Finset R[X]) (f : R[X] → (Ω → ℝ))
    (p : R[X]) (hp : p ∈ s) (A : (Ω → ℝ)) (n : ℕ) :
    family T s (Function.update f p (f p - A)) n =
      family T s f n - family T s (Function.update f p A) n := by
  have he (H : (Ω → ℝ)) : family T s (Function.update f p H) n =
      T.act (p.eval (n:R)) H * ∏ q ∈ s.erase p, T.act (q.eval (n:R)) (f q) := by
    unfold family
    rw [← mul_prod_erase _ _ hp,Function.update_self]
    congr 1
    exact prod_congr rfl (fun q hq => by rw [Function.update_of_ne (mem_erase.mp hq).1])
  rw [he,he,map_sub,sub_mul,family,← mul_prod_erase _ _ hp]


variable [IsProbabilityMeasure μ]

/-- Expand one centered observable at a time. -/
theorem averages_of_centered (hc : Centered T s) : Averages T s := by
  intro f hf w hw
  let A (F : R[X] → Ω → ℝ) (N : ℕ) :=
    av N (fun n => hilb μ (w n * family T s F n))
  suffices ∀ t : Finset R[X], t ⊆ s → ∀ F : R[X] → Ω → ℝ,
      (∀ p, Good μ (F p)) →
      (∀ p ∈ s, p ∉ t → F p = T.proj (f p)) →
      (∀ p ∈ t, F p = f p) →
      Tendsto (fun N => A F N - A (T.proj ∘ f) N) atTop (𝓝 0) by
    exact this s (Subset.refl _) f hf (fun _ hp hn => (hn hp).elim) (fun _ _ => rfl)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ F _ he _
    have eq (n : ℕ) : family T s F n = family T s (T.proj ∘ f) n := by
      exact prod_congr rfl fun p hp => by rw [he p hp (notMem_empty p)]; rfl
    simp only [A,eq,sub_self]
    exact tendsto_const_nhds
  | @insert p t hp ih =>
    intro ht F hF he hf'
    obtain ⟨hps,hts⟩ := insert_subset_iff.mp ht
    let B := T.proj (f p)
    have hB := (hf p).proj T
    have hupdate (x : Ω → ℝ) (hx : Good μ x) : ∀ q, Good μ (Function.update F p x q) := by
      intro q
      by_cases h : q = p
      · subst q; rw [Function.update_self]; exact hx
      · rw [Function.update_of_ne h]; exact hF q
    have hi := ih hts (Function.update F p B) (hupdate _ hB) (by
      intro q hq hn
      by_cases e : q = p
      · subst q; rw [Function.update_self]
      · rw [Function.update_of_ne e,he q hq (by simp [e,hn])])
      (fun q hq => by
        rw [Function.update_of_ne (show q ≠ p by rintro rfl; exact hp hq),hf' q (mem_insert_of_mem hq)])
    have hz : T.proj (Function.update F p (F p - B) p) =ᵐ[μ] 0 := by
      rw [Function.update_self,hf' p (mem_insert_self _ _)]
      exact proj_center T (hf p)
    have h := hc (Function.update F p (F p-B)) (hupdate _ ((hF p).sub hB)) p hps hz w hw
    have eq (n : ℕ) : hilb μ (w n * family T s (Function.update F p (F p-B)) n) =
        hilb μ (w n * family T s F n) - hilb μ (w n * family T s (Function.update F p B) n) := by
      rw [update_sub T s F p hps B,mul_sub]
      exact hilb_sub ((hw n).good.mul (family_good T hF s n))
        ((hw n).good.mul (family_good T (hupdate _ hB) s n))
    have hl := h.add hi
    simp only [A,eq,av_sub,sub_add_sub_cancel,zero_add] at hl
    exact hl

variable {T}

/-- Test convergence against a bounded observable. Only its projection
contributes to the comparison averages. -/
theorem Averages.scalar (ha : Averages T s) (hf : ∀ p, Good μ (f p))
    {w : ℕ → Ω → ℝ} (hw : ∀ n, Weight T (w n)) (hg : Good μ g) :
    Tendsto (fun N => av N (fun n => mean μ (g * (w n * family T s f n))) -
      av N (fun n => mean μ (T.proj g * (w n * family T s (T.proj ∘ f) n)))) atTop (𝓝 0) := by
  have he := (ha f hf w hw).inner (𝕜:=ℝ) (tendsto_const_nhds (x:=hilb μ g))
  simp only [inner_zero_left,inner_sub_left,av_inner] at he
  have hproj (p) : Good μ ((T.proj ∘ f) p) := (hf p).proj T
  have h₁ (n : ℕ) := hilb_pair ((hw n).good.mul (family_good T hf s n)) hg
  have h₂ (n : ℕ) := (hilb_pair ((hw n).good.mul (family_good T hproj s n)) hg).trans
    (mean_proj T hg ((hw n).good.mul (family_good T hproj s n))
      ((hw n).1.mul (family_base T (f:=T.proj ∘ f) (fun p => proj_meas T _) s n)))
  simp only [h₁,h₂] at he
  exact he

end Progressions.PSZ.Mix.Rel
