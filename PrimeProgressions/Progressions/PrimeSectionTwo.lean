import Progressions.Closing
import Progressions.PrimeDensity
import Progressions.LogRatio

/-! Section 2 of Lott–Magyar–Petridis–Pintz, (2.1)–(2.3).
We apply the prime number theorem before pigeonholing. Since the residue
class is chosen by averaging, the modulus-one case suffices. The margin
is rounded inwards, so the selected points lie in the stated box. -/

open Finset Filter Real
noncomputable section
namespace Progressions.Lattice
variable {X W N d k : ℕ} {δ η : ℝ} {A : Finset (Vec d)}

theorem reduced_classes (d W : ℕ) : (residues d {0} W).card = W.totient ^ d := by
  have hc : allowed {0} W = (range W).filter (fun a => W.Coprime a) := by
    ext a
    rw [allowed_mem,mem_filter,mem_range]
    refine and_congr_right fun _ => ⟨fun h => Nat.coprime_of_dvd (fun p hp hd => ?_),?_⟩
    · simpa using h p hp hd 0 (mem_singleton_self _)
    · intro h p hp hd i hi
      rw [mem_singleton.mp hi,add_zero]
      exact fun ha => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,ha⟩) h
  rw [residues,Fintype.card_piFinset_const,hc,Nat.totient_eq_card_coprime]

/-- The estimate before dividing by the number of reduced residue classes.
The factors 3/4 and 1/8 leave 5/8, allowing for log X in place of log N. -/
lemma interior_count (hδ : 0 < δ) (hX : 1 < X) (hN : 1 < N) (hn : N = X / W)
    (hl : log X ^ d ≤ 5/4 * log N ^ d)
    (hπ : 3/4 * volume d d X ≤ (primeBox d X).card)
    (he : (edgeCost d X W (margin N):ℝ) ≤ δ/4/2 * volume d d X)
    (ha : A ⊆ primeBox d X) (hs : δ * (primeBox d X).card ≤ A.card) :
    δ/2 * ((N:ℝ) * W / log N)^d ≤ (interior A X W (margin N)).card := by
  have ht := (Nat.cast_le (α:=ℝ)).mpr (trim (A:=A) (X:=X)
    (fun z hz => ((mem_primeBox z).mp (ha hz)).2) W (margin N))
  rw [Nat.cast_add] at ht
  have hx := log_pos (by exact_mod_cast hX : (1:ℝ) < X)
  have hn' := log_pos (by exact_mod_cast hN : (1:ℝ) < N)
  have hw : (N:ℝ) * W ≤ X := by
    exact_mod_cast (show N * W ≤ X by rw [hn]; exact Nat.div_mul_le_self _ _)
  calc
    _ ≤ δ/2 * ((X:ℝ) / log N)^d := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hw hn'.le) _) (by positivity)
    _ ≤ δ/2 * (5/4 * volume d d X) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_pow,volume,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (X:ℝ)^d)).trans_eq (by ring)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hπ hδ.le]

theorem pigeonhole [NeZero N] (hw : 0 < W)
    (hn : N = X/W) (hW : (W:ℝ) ≤ (margin N:ℝ)^((1:ℝ)/2))
    (ha : A ⊆ primeBox d X)
    (hi : δ/2 * ((N:ℝ) * W / log N)^d ≤ (interior A X W (margin N)).card) :
    ∃ b ∈ residues d {0} W, δ/2 * ((N:ℝ) * W / ((W.totient:ℝ) * log N))^d ≤
      (points A W (margin N) b N).card := by
  have ht := Nat.totient_pos.mpr hw
  have hR : (residues d {0} W).Nonempty := card_pos.mp (by rw [reduced_classes]; positivity)
  have hf := fun z hz => residue_of_interior (X:=X) (prime_support ha) hw
    (by norm_num : (0:ℝ) < 1/2) hW (z:=z) hz
  obtain ⟨b,hb,h⟩ := fullFiber _ _ _ hf hR
  refine ⟨b,hb,?_⟩
  rw [reduced_classes,Nat.cast_pow] at h
  have h' := h.trans (Nat.cast_le.mpr (fiber_points A hw hn (Nat.succ_pos _) b))
  apply le_trans _ ((mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ ((W.totient:ℝ)^d)⁻¹)).trans h')
  apply le_of_eq
  rw [div_pow,div_pow,mul_pow (W.totient:ℝ)]
  ring

/-- Weight (2.2) contributes the scalar in each of the d coordinates. -/
lemma selected_mass [NeZero N] (hw : 0 < W) (hN : 1 < N) (hη : 0 < η) {b : Vec d}
    (h : δ/2 * ((N:ℝ) * W / ((W.totient:ℝ) * log N))^d ≤
      (points A W (margin N) b N).card) :
    δ/2 * (η/10)^d ≤ mass (N:=N) (weight A W (margin N) b (amplitude W N η d)) := by
  have ht := Nat.totient_pos.mpr hw
  have hl := log_pos (by exact_mod_cast hN : (1:ℝ) < N)
  rw [weight_mass,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (amplitude_pos hw hN hη d).le)
  rw [amplitude,scale,mul_assoc,mul_assoc,← mul_pow,← mul_pow]
  exact le_of_eq (by congr 2; field_simp)

/-- Equation (2.1), with N = ⌊X/W⌋ and the paper's factor δ/2. -/
theorem equation_2_1 (d : ℕ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero (size (1/10) X)], ∀ A ⊆ primeBox d X,
      δ * ((primeBox d X).card : ℝ) ≤ A.card →
      let N := size (1/10) X
      let W := modulus (1/10) X
      ∃ b ∈ residues d {0} W, δ/2 * ((N:ℝ) * W / ((W.totient:ℝ) * log N))^d ≤
        (points A W (margin N) b N).card := by
  have ha : (0:ℝ) < 1/10 := by norm_num
  have ha' : (1:ℝ)/10 ≤ 1 := by norm_num
  filter_upwards [eventually_gt_atTop 1,(size_large ha ha').eventually (eventually_gt_atTop 1),
    modulus_bound ha ha',log_margin ha ha' (by norm_num : (0:ℝ) < 1/2) 4,
    size_log_ratio d,density_pnt d,edge_small ha ha' (by positivity : 0 < δ/4) d d]
    with X hX hN hw hlog hl hπ he
  intro inst A hA hs
  exact pigeonhole (primorial_pos _) rfl (hw.trans hlog.le) hA
    (interior_count hδ hX hN rfl hl hπ he hA hs)

/-- Apply the dense model and recurrence estimates to (2.2) in the
residue class selected by (2.1). The step exponent is fixed before δ. -/
theorem from_section_two (hg : GridInput) (hs : BoxEstimates) : latticeTheorem := by
  classical
  intro d hd l P v hp hgen
  let F := vectorFamily P v
  let e := (Fintype.equivFin (Set.range F)).symm
  let Q := fun j => (e j).val
  have hi : Function.Injective Q := fun _ _ h => e.injective (Subtype.ext h)
  have hv : Vanishes Q := by
    intro j i
    obtain ⟨u,hu⟩ := (e j).property
    rw [show Q j = F u from hu.symm]
    simp [F,vectorFamily,hp]
  have hq : generalPosition Q := by
    intro a b hab i i'
    obtain ⟨u,hu⟩ := (e a).property
    obtain ⟨z,hz⟩ := (e b).property
    have hne : u ≠ z := by
      rintro rfl
      exact hab (hi (hu.symm.trans hz))
    rw [show Q a = F u from hu.symm, show Q b = F z from hz.symm]
    exact hgen u z hne i i'
  have ha : (0:ℝ) < 1/10 := by norm_num
  have ha' : (1:ℝ)/10 ≤ 1 := by norm_num
  obtain ⟨L,hL,η,hη,hη',χ,hχ,ht⟩ := transfer_of_boxes ha ha' (hs d hd _ Q hv hq hi)
  refine ⟨4+L+1,by omega,fun δ hδ => ?_⟩
  let ρ := δ/2 * (η/10)^d
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨c,hc,hc'⟩ := recurrence_of_grid hg hv (ρ/4) (by positivity)
  let τ := min (ρ/2) (c/2)
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  filter_upwards [(size_large ha ha').eventually (eventually_gt_atTop 1),
    equation_2_1 d hδ,small_steps ha ha' hv L,lifted_step ha ha' L,
    ht τ hτ,(limits_grow ha ha' hL).eventually hc']
    with X hN hres hsmall hstep ht' hrec
  intro A hA hsize
  let _ : NeZero (size (1/10) X) := ⟨by omega⟩
  have hW : 0 < modulus (1/10) X := primorial_pos _
  obtain ⟨b,hb,hcount⟩ := hres A hA hsize
  have hf := selected_mass hW hN hη hcount
  have hdom := dominated hχ hW hN (Nat.lt_succ_sqrt' (size (1/10) X)).le hη
    (by norm_num : (0:ℝ)<1/2) hη' (prime_support hA) b
  simp only [card_singleton,one_mul] at hdom
  obtain ⟨g,hg',hm,havg⟩ := ht' b hb _ hdom
  have hpos := positive_of_model hc (hrec (modulus (1/10) X) (size (1/10) X) hW) hf hg'
    (hm.trans (min_le_left _ _)) (havg.trans (min_le_right _ _))
  obtain ⟨x,y,⟨hx,hy,hxy⟩,hy'⟩ := extract hv hW hsmall hpos
  refine ⟨x,y,⟨hx,hy,?_⟩,(Nat.cast_le.mpr hy').trans_lt hstep⟩
  intro j
  obtain ⟨u,hu⟩ := e.surjective ⟨F j,Set.mem_range_self j⟩
  change ∃ z ∈ A, ∀ i, (z i:ℤ) = (x i:ℤ) + (F j i).eval (y:ℤ)
  rw [← show Q u = F j from congrArg Subtype.val hu]
  exact hxy u

end Progressions.Lattice
