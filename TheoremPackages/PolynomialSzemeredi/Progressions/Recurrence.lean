import Progressions.Averages
import Progressions.PrimeLatticePaper
import Progressions.GeneralizedTwins

/-! A single instance of finite polynomial Szemerédi on the coefficient grid
gives uniform constants as W varies. -/
open Finset Filter PrimeLattice
noncomputable section
namespace Progressions

theorem count_dilations {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℕ)
    (ht : ∀ i, 0 < t i) {T M : ℕ} (hT : 0 < T) (htu : ∀ i, t i ≤ T) (hM : T ≤ M)
    {b : ℝ} (hb : 0 < b) (f : ℕ → ℝ) (hf : ∀ y, 0 ≤ f y)
    (h : ∀ r, b ≤ ∑ i, f (r * t i)) :
    b / (2 * T * Fintype.card ι) ≤ (∑ y ∈ Icc 1 M, f y) / M := by
  have hc : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 < M := hT.trans_le hM
  have h' := sum_le_sum (s:=Icc 1 (M/T)) (fun r _ => h r)
  rw [sum_comm] at h'
  have hi := h'.trans (sum_le_sum (s:=univ) fun i _ => dilated_sum
    (M:=M) (ht i) (htu i) f hf)
  simp only [sum_const,card_univ,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at hi
  have hx : 1 ≤ M/T := (Nat.le_div_iff_mul_le hT).mpr (by simpa)
  have hx' : M ≤ 2 * T * (M/T) := by
    calc
      _ ≤ (M/T+1)*T := ((Nat.div_lt_iff_lt_mul hT).mp (Nat.lt_succ_self _)).le
      _ ≤ (2*(M/T))*T := Nat.mul_le_mul_right T (by omega)
      _ = _ := by ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hx'' : (M:ℝ) ≤ 2*T*((M/T:ℕ):ℝ) := by exact_mod_cast hx'
  calc
    _ ≤ b * (2*T*((M/T:ℕ):ℝ)) := mul_le_mul_of_nonneg_left hx'' hb.le
    _ = (2*(T:ℝ)) * (((M/T:ℕ):ℝ) * b) := by ring
    _ ≤ (2*(T:ℝ)) * ((Fintype.card ι:ℝ) * ∑ y ∈ Icc 1 M, f y) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

theorem recurrence_of_grid (hg : GridInput) {d k : ℕ} {P : Family d k}
    (hp : Vanishes P) : Recurrence P := by
  classical
  intro δ hδ
  obtain ⟨m,hm,h⟩ := hg _ _ _ (coeffs P) (δ/4) (by positivity)
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨C⟩ := make_choices h
  let I := AllSets d (commonPolynomialDegree P) m
  let T := univ.sup C.t + 1
  have ht : 0 < T := Nat.succ_pos _
  have hu (E : I) : C.t E ≤ T := Nat.le_succ_of_le (le_sup (f:=C.t) (mem_univ E))
  let b := (δ/4)^k * (δ/2)
  have hb : 0 < b := by unfold b; positivity
  have hi : 0 < Fintype.card I := Fintype.card_pos
  refine ⟨b / (2 * T * Fintype.card I),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T] with M hM
  intro W N hN hw g hbound hmass
  exact count_dilations C.t C.pos ht hu hM hb (fun y => mass (productAt P W y g))
    (fun y => div_nonneg (sum_nonneg fun x _ => prod_nonneg fun j _ => (hbound _).1)
      (by positivity)) (mass_lower hp hw hδ C g hbound hmass)

theorem lattice_of_grid_and_sieve (hg : GridInput) (hs : Lattice.SieveInput) :
    latticeTheorem :=
  Lattice.theorem_1_of_inputs (fun _ _ _ _ hp _ _ => recurrence_of_grid hg hp) hs

theorem twins_of_grid_and_sieve (hg : GridInput) (hs : Twins.SieveInput) :
    Twins.twinTheorem :=
  Twins.theorem_1_of_inputs (fun _ _ hp _ => recurrence_of_grid hg hp) hs

theorem gap_of_grid_sieve_polymath (hg : GridInput) (hs : Twins.SieveInput)
    (hp : Twins.PolymathInput) : Twins.GapConclusion :=
  Twins.corollary_1_2 hp (twins_of_grid_and_sieve hg hs)

end Progressions
