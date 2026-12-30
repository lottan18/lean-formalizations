import Progressions.BoundedCompare
import Progressions.Inputs

/-! Bounded concatenation at the narrow scales in the prime lattice proof.
Use the existing repeated coefficient system, with a fixed number of
repetitions independent of the accuracy. -/

open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BoundedSplit
open GCS

open Filter Reference PET
open Progressions.Dual Progressions.Repair Progressions.Forms

variable {d s m N H M K L : ℕ}

theorem short_length (h : K+1 ≤ H) :
    0 < H/(K+1) ∧ (K+1)*(H/(K+1)) ≤ H ∧ H ≤ (2*(K+1))*(H/(K+1)) := by
  let L := H/(K+1)
  have hp : 0 < L := Nat.div_pos h (Nat.succ_pos _)
  refine ⟨hp,Nat.mul_div_le _ _,?_⟩
  have hu : H < (L+1)*(K+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self L)
  calc
    H ≤ (L+1)*(K+1) := hu.le
    _ ≤ (2*L)*(K+1) := Nat.mul_le_mul_right _ (by omega)
    _ = (2*(K+1))*L := by ring

def repetitions (m s : ℕ) := count m s * 2

theorem repetitions_pos (m s : ℕ) [NeZero s] : 0 < repetitions m s :=
  Nat.mul_pos (count_pos m s) (by decide)

/-- Quantitative cost of removing the common multiplier and inserting
all remaining repetitions of the original coefficients. -/
def threshold (m s K : ℕ) (η : ℝ) :=
  ((η ^ (2^count m s : ℕ)) / costOfDilate (2*(K+1)) (count m s)) ^
    (2^(s * repetitions m s) : ℕ)

theorem threshold_pos (m s K : ℕ) {η : ℝ} (hη : 0 < η) : 0 < threshold m s K η := by
  have := costOfDilate_pos (by positivity : 0 < 2*(K+1)) (count m s)
  unfold threshold
  positivity

theorem unscale [NeZero s] [NeZero L] [NeZero H] [NeZero N]
    (hk : 0 < K) (h : (K+1)*L ≤ H) (hu : H ≤ 2*(K+1)*L)
    (Q : Slopes s d) (μ : Fin s → Mon) (f : Box d N → ℝ) (hf : ∀ x, |f x| ≤ 1)
    {η : ℝ} (hη : 0 < η) (hl : η ≤ power (sides L (scaled m K (selected N Q μ))) f) :
    threshold m s K η ≤ power (sides H (fixedBox N (repetitions m s) Q μ)) f := by
  let v := selected N Q μ
  have hc := costOfDilate_pos (by positivity : 0 < 2*(K+1)) (count m s)
  have hb := compare_all hk h hu (fun j => v (source m s j)) f
  have hx : η ^ (2^count m s : ℕ) / costOfDilate (2*(K+1)) (count m s) ≤
      power (twice (sides H (fun j => v (source m s j)))) f := by
    rw [div_le_iff₀ hc,mul_comm]
    exact (pow_le_pow_left₀ hη.le hl _).trans hb
  exact (pow_le_pow_left₀ (by positivity) hx _).trans (compare_padded (m := m) v f hf)

/-- The needed bounded implication on the longer intervals available in
the narrow progression argument. No growth condition on the modulus or
the coefficient bound enters this comparison. -/
theorem narrow (d m s : ℕ) (hd : 0 < d) (hm : 0 < m) (hs : 0 < s) :
    ∃ t : ℕ, 0 < t ∧ ∀ a : ℝ, 0 < a → ∃ κ : ℝ, 0 < κ ∧
    ∀ᶠ H : ℕ in atTop, ∀ M N V : ℕ, ∀ [NeZero N], H^(2*m+1) ≤ M →
    ∀ (Q : Slopes s d) (μ : Fin s → Mon), Eligible m V Q → Selection Q μ →
      Concatenation M H (variableBox N H m Q) (fixedBox N t Q μ) a κ := by
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero s := ⟨hs.ne'⟩
  have ht := repetitions_pos m s
  let : NeZero (s * repetitions m s) := ⟨(Nat.mul_pos hs ht).ne'⟩
  refine ⟨repetitions m s,ht,?_⟩
  intro a ha
  obtain ⟨K,P,η,hK,hP,hη,hb⟩ := extract_PET m s ha
  have hθ := threshold_pos m s K hη
  refine ⟨threshold m s K η / 2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop P,eventually_ge_atTop (K+1)] with H hh hhk
  intro M N V instN hM Q μ hQ hμ f hf hlarge
  have hp := hP.trans_le hh
  let : NeZero H := ⟨hp.ne'⟩
  let : NeZero M := ⟨((pow_pos hp _).trans_le hM).ne'⟩
  obtain ⟨hL,hL',hL''⟩ := short_length hhk
  let : NeZero (H/(K+1)) := ⟨hL.ne'⟩
  have hl : lengths m H M (H/(K+1)) := by
    rw [lengths,if_neg hm.ne']
    apply le_trans _ hM
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
  have hbig := hb H M _ N d V hh hl Q μ hQ hμ f hf hlarge
  rw [sides_power]
  exact (half_lt_self hθ).trans_le (unscale hK hL' hL'' Q μ f hf hη hbig)

/-- Combine the polynomial forms and PET estimates directly. Once the
number of parameters has been fixed, require `h ≥ 2*m+1` in the existing
eventual choice of logarithmic scales. -/
theorem combine {d k : ℕ} {P : Family d k} {T : Finset ℕ}
    {w ε : ℝ} {χ : ℝ → ℝ} (hd : 0 < d) (hp : generalPosition P)
    (hw : 0 < w) (hw' : w ≤ 1) (he : 0 < ε) (hc : Cutoff χ)
    (hP : PETBound P T w χ) (hF : Rectangles d T w χ (full d T)) :
    Input P T w ε := by
  obtain ⟨m,s,C,hm,hs,p,hp₀,hpet⟩ := hP
  obtain ⟨t,ht,hkk⟩ := narrow d m s hd hm hs
  obtain ⟨z,hz,hforms⟩ := hF m s C t hm hs ht
  obtain ⟨u,hu,hu'⟩ := exists_between (show 0 < min (ε/2) (min p z) by positivity)
  obtain ⟨huε,hup,huz⟩ := (lt_min_iff.mp hu').imp_right (fun h => lt_min_iff.mp h)
  obtain ⟨h,hh,hpet',hf⟩ :=
    ((eventually_ge_atTop (2*m+1)).and ((hpet u hu hup).and (hforms u hu huz))).exists
  have hh' : 0 < h := by omega
  refine ⟨h,hh',u,hu,huε,χ,hc,s,s*t,hs,?_⟩
  intro τ hτ
  obtain ⟨θ,hθ,hv⟩ := hpet' τ hτ
  refine ⟨θ,hθ,?_⟩
  intro a ha
  obtain ⟨κ,hκ,hbound⟩ := hkk a ha
  refine ⟨κ,hκ,?_⟩
  intro γ hg
  filter_upwards [hv,hf γ hg,(limits_grow hw hw' hh').eventually hbound,
    (size_large hw hw').eventually (scales hh),
    (limits_grow hw hw' hh').eventually (eventually_gt_atTop 0)]
    with X hv' hf' hk' hi hH
  intro inst b hb
  obtain ⟨Q,hQ,hne,hsmall,hvon⟩ := hv' b hb
  have hW : 0 < modulus w X := primorial_pos _
  have hgood := hQ.eligible hp hW hne hsmall
  obtain ⟨μ,hμ⟩ := hgood.select
  have hk := hk' _ (size w X) _ hi Q μ hgood hμ
  obtain ⟨hmix,horig⟩ := hf' b hb Q μ hgood hμ
  let _ : NeZero (stepLimit h (size w X)) := ⟨hH.ne'⟩
  exact ⟨Fin m → Fin (stepLimit h (size w X)),inferInstance,inferInstance,
    variableBox (size w X) (stepLimit h (size w X)) m Q,fixedBox (size w X) t Q μ,hk,hmix,horig,hvon⟩

end Progressions.BoundedSplit
