import Progressions.SelbergError
import Progressions.TerminalFormsRect
import Progressions.ScalarForms

/-! # Vector correlations with arbitrary rectangular samples

For each fixed parameter value, the cyclic average in (2.8) is a product
of the scalar cyclic averages of (2.6), with coordinate-dependent residues.
The truncation error is uniform in these parameters and residues.
-/
open Finset Real Filter PrimeLattice.IndependentBases PrimeLattice.BoxDuals
open scoped Topology
noncomputable section
namespace Progressions.Selberg

variable {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
  {χ : ℝ → ℝ} {W b N k d : ℕ} {η ε C : ℝ}

theorem coprime_residues {v : Vec d} (hv : v ∈ Progressions.residues d {0} W) (i : Fin d) :
    Nat.Coprime W (v i) := by
  have he : v i ∈ allowed {0} W := Fintype.mem_piFinset.mp hv i
  exact Nat.coprime_of_dvd (fun p hp hd => by
    simpa using (allowed_mem.mp he).2 p hp hd 0 (by simp))

omit [Fintype α] in
theorem subproduct_eq [NeZero N] (m : σ → ℕ) (q : α → Fin d → MvPolynomial σ ℤ)
    (S : Finset α) (χ : ℝ → ℝ) (W : ℕ) (η : ℝ) (v : Vec d) :
    Forms.subproduct (Rect.shift N m q) (majorant {0} χ W η v) S =
      average (fun z : ∀ i, Fin (m i) => ∏ i, cyclic N χ W (v i) ((N:ℝ)^η)
        (fun a : S => MvPolynomial.eval (Rect.sample m z) (q a.val i))) := by
  rw [Forms.subproduct, Forms.majorant_zero_eq_tensor]
  apply congrArg average
  funext z
  unfold cyclic
  rw [Axis.prod_average (fun i x => ∏ a : S, localWeight χ W ((N:ℝ)^η)
    (W * (x + ((MvPolynomial.eval (Rect.sample m z) (q a.val i) : ℤ) : ZMod N)).val + v i))]
  apply congrArg average
  funext x
  unfold Forms.tensor
  rw [← prod_coe_sort,Finset.prod_comm]
  rfl

theorem range_le (hN : 1 < N) (hη : η * (10*k+2:ℕ) ≤ (1:ℝ)) :
    ((N:ℝ)^η)^(10*k+2) ≤ N := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ N)]
  exact (rpow_le_rpow_of_exponent_le hn.le hη).trans_eq (rpow_one _)

/-- After choosing the sieve exponent, no dependence on the residue,
the number of forms up to k, or the integer shifts remains in this error. -/
theorem eventually_cyclic_error (hχ : Cutoff χ) (hC : ∀ x, |χ x| ≤ C) (hc : 1 ≤ C)
    (hη : 0 < η) (hkη : η * (10*k+2:ℕ) ≤ (1:ℝ)) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ {α : Type} [Fintype α], Fintype.card α ≤ k →
    ∀ W b : ℕ, 1 < W → Nat.Coprime W b →
    ∀ h : α → ℤ, (∀ i, |h i| ≤ (N.sqrt:ℤ)) →
      |cyclic N χ W b ((N:ℝ)^η) h - main χ W b ((N:ℝ)^η) h| ≤ ε := by
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  have hs := (tendsto_const_nhds (x := 5*C^(2*k))).div_atTop ht
  filter_upwards [eventually_gt_atTop 1,hs.eventually (gt_mem_nhds he)] with N hN hε
  intro _ β _ hk W b hw hb h hh
  exact (cyclic_error hχ hC hc (one_lt_rpow (by exact_mod_cast hN : (1:ℝ)<N) hη)
    hw hb hh hk (range_le hN hkη)).trans hε.le

end Progressions.Selberg
