import FunctionFieldBourgain.OscillatoryIntegral

/-! Appendix C, Gauss sums. The denominator obstruction in the cited
Lê–Liu–Wooley Lemma 7.5 needs 2m ≤ k n, where m = deg h and n
is the scale at which the inverse theorem is applied. Here we isolate
that condition and prove the argument as printed for k > 1. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {r : ι → ℕ}

omit [Fintype F] in
theorem denominator_obstruction {β : Torus F} {h : F[X]} (hh : Reduced h β)
    {n k : ℕ} {L : ℝ} (ha : Approx k n L β) (hn : 2*h.natDegree ≤ k*n) :
    (h.natDegree:ℝ) ≤ L := by
  obtain ⟨g,hg,h₁,h₂⟩ := ha
  by_contra! hL
  let α := β.comp (LinearMap.mulLeft F g)
  have he : Kills h α := fun x hx => hh.2.1 _ (dvd_mul_of_dvd_right hx _)
  have hz : α = 0 := by
    apply kills_of_close hh.1 he
    intro x hx hd
    apply h₂ x hx
    have h₃ : (2:ℝ)*h.natDegree ≤ (k:ℝ)*n := by exact_mod_cast hn
    have h₄ : (x.natDegree:ℝ)+1 ≤ h.natDegree := by
      exact_mod_cast (show x.natDegree+1 ≤ h.natDegree from hd)
    linarith
  have hkill : Kills g β := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.congr_fun hz x
  have hd : (h.natDegree:ℝ) ≤ g.natDegree :=
    Nat.cast_le.mpr (natDegree_le_of_dvd (hh.2.2 g hkill) hg.ne_zero)
  exact hL.not_ge (hd.trans h₁)

theorem threshold_anti (F : Type*) [Field F] [Fintype F] {a b : ℝ} (h : a ≤ b) :
    threshold F b ≤ threshold F a :=
  ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fintype.one_lt_card (α:=F)).le)
    (neg_le_neg h)

/-- Normalized form of (GaussInit), outside the finitely many small
degrees. The individual reduced denominator has degree m−deg dᵢ. -/
theorem GaussInit (hc : Simultaneous F r) :
    ∃ K : ℝ, 1 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ β : ι → Torus F,
      Height β m → ∀ i, ∀ h : F[X], Reduced h (β i) → ∀ n : ℕ, m ≤ n → 2*m ≤ r i*n →
      ‖weyl r n β‖ₑ ≤ threshold F (h.natDegree / K - ε*m) := by
  obtain ⟨c,C,D,hc,hC,hD,N,h⟩ := hc
  let K := max (max 2 C) (1/c)
  have hK₁ : 2 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK₂ : C ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK₃ : 1 ≤ K*c := (div_le_iff₀ hc).mp (le_max_right _ _)
  have hK : 0 < K := by linarith
  refine ⟨K,by linarith,?_⟩
  intro ε hε
  refine ⟨max N ⌈(D+1)/ε⌉₊,?_⟩
  intro m hm β hβ i g hg n hmn hr
  have hm' : N ≤ n := ((le_max_left _ _).trans hm).trans hmn
  have hs : D+1 ≤ m*ε :=
    (div_le_iff₀ hε).mp (Nat.ceil_le.mp ((le_max_right _ _).trans hm))
  obtain ⟨a,ha,hd,ha'⟩ := hβ.1
  have hgm : g.natDegree ≤ m := (natDegree_le_of_dvd (hg.2.2 _ (ha' i)) ha.ne_zero).trans hd.le
  let η := (g.natDegree:ℝ)/K - ε*m
  by_cases hη : η ≤ 0
  · have hh := threshold_anti F hη
    rw [show threshold F 0 = 1 by simp [threshold]] at hh
    exact (weyl_le_one _ _ _).trans hh
  have he : 0 ≤ η := (lt_of_not_ge hη).le
  have hu : η ≤ c*n := by
    apply le_trans (sub_le_self _ (show 0 ≤ ε*m by positivity))
    rw [div_le_iff₀ hK]
    have hh : (g.natDegree:ℝ) ≤ n := Nat.cast_le.mpr (hgm.trans hmn)
    linarith [mul_le_mul_of_nonneg_right hK₃ (show (0:ℝ) ≤ n by positivity)]
  by_contra! h₀
  have hv := h n hm' β η he hu h₀.le i
  have hh := denominator_obstruction hg hv ((Nat.mul_le_mul_left 2 hgm).trans hr)
  have ht : η*K = g.natDegree - ε*m*K := by unfold η; rw [sub_mul,div_mul_cancel₀ _ hK.ne']
  linarith [mul_le_mul_of_nonneg_right hK₂ he,
    mul_le_mul_of_nonneg_left hK₁ (show 0 ≤ ε*m by positivity)]

/-- The last step of the Gauss sum estimate. Choose a large coordinate
denominator by lcm and apply GaussInit with ε=1/(2kK). -/
theorem GaussSumBound_of_scales (hc : Simultaneous F r)
    (hs : ∀ m (β : ι → Torus F), Height β m → ∀ i,
      ∃ n : ℕ, m ≤ n ∧ 2*m ≤ r i*n ∧ weyl r n β = weyl r m β) :
    ∃ B z : ℝ≥0∞, B ≠ ∞ ∧ z < 1 ∧ GaussDecay F r B z := by
  obtain ⟨K,hK,h⟩ := GaussInit hc
  let k := max 1 (Fintype.card ι)
  have hk : 0 < k := le_max_left 1 _
  let ε : ℝ := 1/(2*k*K)
  have hK' : 0 < K := by linarith
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨N,hN⟩ := h ε he
  let M := N+1
  refine ⟨(threshold F ε ^ M)⁻¹,threshold F ε,
    ENNReal.inv_ne_top.mpr (pow_ne_zero _ (threshold_pos _ _).ne'),threshold_lt he,?_⟩
  intro m β hβ
  apply absorb_small he M m
  intro hm
  obtain ⟨i,g,hg,hd⟩ := large_denominator (mem_centers.mp hβ) (by unfold M at hm; omega)
  obtain ⟨n,hn,hn',heq⟩ := hs m β (mem_centers.mp hβ) i
  rw [← heq]
  apply (hN m (Nat.le_succ N |>.trans hm) β (mem_centers.mp hβ) i g hg n hn hn').trans
  apply threshold_anti
  have hd' : (m:ℝ) ≤ k*(g.natDegree:ℝ) := by
    exact_mod_cast hd.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  have hh : 2 * ε * m ≤ (g.natDegree:ℝ)/K := by
    unfold ε
    field_simp
    linarith
  linarith

/-- Printed scale n=m. This is precisely the setting covered by
the last contradiction of Lê–Liu–Wooley's proof. -/
theorem GaussSumBound (hr : ∀ i, 2 ≤ r i) (hc : Simultaneous F r) :
    ∃ B z : ℝ≥0∞, B ≠ ∞ ∧ z < 1 ∧ GaussDecay F r B z :=
  GaussSumBound_of_scales hc (fun m _ _ i =>
    ⟨m,le_rfl,Nat.mul_le_mul_right m (hr i),rfl⟩)

end FunctionFieldBourgain
