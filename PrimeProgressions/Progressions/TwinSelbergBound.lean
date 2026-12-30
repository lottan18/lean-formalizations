import Progressions.TwinMain
import Progressions.TwinSelbergError

/-! # Scalar sieve estimate for sites with arbitrary reduced residues

The finite Euler sum is evaluated at the translated offsets Whᵢ+bᵢ.
No reduction of bᵢ modulo W is made, including when bᵢ=W+t.
-/
open Real Filter
open scoped Topology
noncomputable section
namespace Progressions.Selberg

variable {w C : ℝ} {χ : ℝ → ℝ}

theorem MainAll.site_cyclic_bound (h : MainAll w χ)
    (hw : 0 < w) (hw' : w ≤ 1) (hχ : Cutoff χ) (hc : ∀ x, |χ x| ≤ C) (K : ℕ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u < u₀ →
    u ≤ 1 ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero (size w X)],
    ∀ {α : Type} [Fintype α], Fintype.card α ≤ K →
    ∀ b : α → ℕ, (∀ i, Nat.Coprime (Progressions.modulus w X) (b i)) →
    ∀ h : α → ℤ, (∀ i, |h i| ≤ ((size w X).sqrt:ℤ)) →
      let R := (size w X:ℝ)^u
      |siteCyclic (size w X) χ (Progressions.modulus w X) b R h - 1| ≤
        2*ε + A * (exp (A * badMass (level w X) (R ^ log R)
          (siteShifts (Progressions.modulus w X) b h)) - 1) := by
  obtain ⟨r,hr,hr'⟩ := h K
  refine ⟨min r (min 1 (1 / ((10*K+2:ℕ):ℝ))), by positivity,?_⟩
  intro u hu hu'
  obtain ⟨hur,hu₁,hk⟩ := (lt_min_iff.mp hu').imp_right lt_min_iff.mp
  have hku := ((lt_div_iff₀ (by positivity : (0:ℝ) < ((10*K+2:ℕ):ℝ))).mp hk).le
  obtain ⟨a,ha,hf⟩ := hr' u hu hur
  refine ⟨hu₁.le,a,ha,?_⟩
  intro ε he
  have hc' : ∀ x, |χ x| ≤ max 1 C := fun x => (hc x).trans (le_max_right _ _)
  have hs := (tendsto_const_nhds (x := 5*(max 1 C)^(2*K))).div_atTop (range_grows hw hw' hu)
  filter_upwards [hf ε he,Reference.modulus_gt hw,hs.eventually (gt_mem_nhds he),
    (size_large hw hw').eventually (eventually_gt_atTop 1)] with X hmain hW herr hN
  intro inst β _ hβ b hb h hh
  have hR := one_lt_rpow (by exact_mod_cast hN : (1:ℝ)<size w X) hu
  have ht := site_cyclic_error hχ hc' (le_max_left _ _) hR hW hb hh hβ (range_le hN hku)
  dsimp only
  refine (abs_sub_le _ (main χ (Progressions.modulus w X) 1 ((size w X:ℝ)^u)
    (siteShifts (Progressions.modulus w X) b h)) _).trans ?_
  rw [two_mul,add_assoc]
  exact add_le_add (ht.trans herr.le) (hmain hβ 1 (Nat.coprime_one_right _) _)

end Progressions.Selberg
