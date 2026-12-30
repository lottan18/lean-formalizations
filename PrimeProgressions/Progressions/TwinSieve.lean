import Progressions.TwinSelbergBound
import Progressions.TwinMain
import Progressions.TwinMoment
import Progressions.TwinSelbergDensity

/-! Proposition 6.1 of Lott–Ponagandla. Pairs from the same vertex
are harmless above the diameter of the tuple. All other pairs are
handled together using the moment on the actual rectangular box. -/

open Finset Real Filter PrimeLattice.IndependentBases PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
open scoped Classical
noncomputable section
namespace Progressions.Selberg

variable {α σ : Type} [Fintype σ] [DecidableEq σ] {W N k : ℕ}
  {A ε δ w : ℝ} {T : Finset ℕ}

theorem tuple_subproduct [NeZero N] (m : σ → ℕ)
    (q : α → Fin 1 → MvPolynomial σ ℤ)
    (S : Finset α) (T : Finset ℕ) (χ : ℝ → ℝ) (W : ℕ) (u : ℝ) (v : Vec 1) :
    Forms.subproduct (Rect.shift N m q) (majorant T χ W u v) S =
      average (fun z : ∀ i, Fin (m i) =>
        siteCyclic N χ W (fun a : ↥S × ↥T => v 0 + a.2.val) ((N:ℝ)^u)
          (fun a => MvPolynomial.eval (Rect.sample m z) (q a.1.val 0))) := by
  rw [Twins.TwinForms.subproduct_eq,Twins.TwinForms.scalar]
  apply congrArg average
  funext z
  unfold Twins.TwinForms.scalarAt siteCyclic
  apply congrArg average
  funext x
  rw [Fintype.prod_prod_type]
  rw [← prod_coe_sort]
  apply prod_congr rfl
  intro a _
  rw [← prod_coe_sort]
  simp only [Nat.add_assoc,Rect.shift]

lemma average_bound {X : Type} [Fintype X] [Nonempty X]
    (F b : X → ℝ) (ha : 0 ≤ A) (hb : ∀ t, 0 ≤ b t)
    (hk : A ≤ k)
    (hf : ∀ t, |F t - 1| ≤ 2*δ + A * (exp (A*b t) - 1))
    (hm : average (fun t => exp ((k:ℝ)*b t) - 1) ≤ δ) :
    |average F - 1| ≤ 2*δ + A*δ := by
  have hf' (t : X) : |F t - 1| ≤ 2*δ + A * (exp ((k:ℝ)*b t) - 1) :=
    (hf t).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (hb t))) _) ha) _)
  have he : average F - 1 = average (fun t => F t - 1) := by
    have h := average_const (X:=X) (1:ℝ)
    unfold average at h ⊢
    rw [sum_sub_distrib,sub_div,h]
  rw [he]
  apply (abs_average_le_average_abs _).trans
  apply (average_mono hf').trans
  rw [BadPrime.average_affine]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm ha)


theorem tuple_forms (T : Finset ℕ) (hw : 0 < w) (hw' : w ≤ 1) :
    Rect.Estimate 1 T w χ := by
  intro J K D C
  obtain ⟨A,hA⟩ := bounded
  obtain ⟨u₀,hu₀,hcy⟩ := (main_all hw hw').site_cyclic_bound hw hw' cutoff hA (K*T.card)
  refine ⟨u₀,hu₀,?_⟩
  intro u hu hu'
  obtain ⟨hu₁,a,ha,hmain⟩ := hcy u hu hu'
  let k := ⌈a⌉₊ + 1
  have hk : 0 < k := Nat.succ_pos _
  have hka : a ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  filter_upwards [eventually_ge_atTop (4*k+4)] with l hl
  intro ε he
  let δ := ε / (2+a)
  have hd : 0 < δ := by unfold δ; positivity
  have ht : 2*δ + a*δ ≤ ε := by
    unfold δ
    rw [← add_mul,mul_div_cancel₀ ε (by positivity : (2:ℝ)+a ≠ 0)]
  have hn := size_large hw hw'
  filter_upwards [hmain δ hd,Rect.eventually_shift_bound hw hw' J D C (2*l^2),
    Rect.eventually_twin_moment hw hw' T J K D C hk hd,
    hn.eventually (eventually_gt_atTop 1), hn.eventually (Rect.length_order (show 0 < l by omega))]
    with X hcyclic hshift hex hN hlen
  intro inst v hv β τ _ _ _ hj hK m hm q hq S
  let N := size w X
  let R := (N:ℝ)^u
  let Z := R ^ log R
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hR : 1 < R := Real.one_lt_rpow hN' hu
  have hr : R ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hN'.le hu₁).trans_eq (Real.rpow_one _)
  have hZ : Z ≤ BadPrime.ceiling N := BadPrime.sieve_ceiling hR.le hr
  have hs := (card_le_univ S).trans hK
  have hp (i : τ) : 0 < m i := (Nat.sqrt_pos.mpr hlen.1).trans_le (hm i).1
  have : Nonempty (∀ i, Fin (m i)) := ⟨fun i => ⟨0,hp i⟩⟩
  have hmass := hex l hl hj m (fun j => (hm j).1) q hq S hs Z hZ (v 0)
  rw [tuple_subproduct]
  have hc : Fintype.card (↥S × ↥T) ≤ K*T.card := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe]
    exact Nat.mul_le_mul_right _ hs
  let b := fun a : ↥S × ↥T => v 0 + a.2.val
  let p := fun z : ∀ i, Fin (m i) => fun a : ↥S × ↥T =>
    MvPolynomial.eval (Rect.sample m z) (q a.1.val 0)
  refine le_trans (average_bound _ (fun z => badMass (level w X) Z
    (siteShifts (Progressions.modulus w X) b (p z))) ha
    (fun _ => badMass_nonneg _ _ _) hka ?_ hmass) ht
  intro z
  exact hcyclic hc b (fun a => (Twins.TwinForms.shifted_coprime hv a.2.property).symm) (p z)
    (fun a => hshift hj m (fun j => (hm j).2) (q a.1.val 0) (hq.bound _ 0) z)

end Progressions.Selberg
