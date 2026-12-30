import Early.CoverNormalize

/-! Proposition 3.2. The four systems below are in the order displayed
in the paper. One member of each of the other four pairs is obtained
by multiplication by 7. -/
open Finset
namespace Early.Cover

variable {S T : System}

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem four_valid {C : Code} (h : C ∈ four) : Large C.toFinset := by
  have ht : ∀ C ∈ four, Test C.toFinset 144 11 3 := by
    unfold Test Valid high divides Covered
    decide +kernel
  obtain ⟨hv,hd,hk,hl,hc⟩ := (ht C h).spec (by decide)
  exact ⟨hv,hd,hl,hk.le,hv.covers_iff.mp hc⟩

theorem paired {C : Code} (h : C ∈ eight) (hv : Large C.toFinset) :
    ∃ R ∈ four, Equivalent C.toFinset R.toFinset := by
  have ht : ∀ C ∈ eight, ∃ R ∈ four,
      C=R ∨ affine 7 0 C.toFinset = R.toFinset := by decide +kernel
  obtain ⟨R,hR,h|h⟩ := ht C h
  · subst R
    exact ⟨C,hR,Equivalent.refl hv.1⟩
  · have he : (103:ℤ)*7 ≡ 1 [ZMOD (144:ℕ)] := by decide
    exact ⟨R,hR,7,103,0,he.of_dvd (Nat.cast_dvd_cast hv.period_dvd),h⟩

theorem four_exhaustive (h : Large S) : ∃ R ∈ four, Equivalent S R.toFinset := by
  obtain ⟨T,hT,he,hg⟩ := h.normalize
  obtain ⟨C,hC,hc⟩ := hT.eight_cases hg
  subst T
  obtain ⟨R,hR,hu⟩ := paired hC hT
  exact ⟨R,hR,Equivalent.trans h.1 he hu⟩

theorem translation_zero {a n : ℤ} (hd : Distinct T) (he : affine a n S = T) {m : ℕ}
    (hm : 0 < m) (hs : (0,m) ∈ S) (ht : (0,m) ∈ T) : n ≡ 0 [ZMOD (m:ℤ)] := by
  have hm' : act a n (0,m) ∈ T := he ▸ (mem_image_of_mem (act a n) hs)
  have hu := hd hm' ht rfl
  simpa using ((act_iff (c := (0,m)) hm hm).mp hu).2

theorem four_scaled {C R : Code} (hc : C ∈ four) (hr : R ∈ four)
    (he : Equivalent C.toFinset R.toFinset) :
    ∃ a ∈ range 144, affine (a:ℤ) 0 C.toFinset = R.toFinset := by
  obtain ⟨a,b,n,h,he⟩ := he
  have ht : ∀ C ∈ four, (0,9) ∈ C.toFinset ∧ (0,16) ∈ C.toFinset := by decide +kernel
  have hd := (four_valid hr).2.1
  have h₉ := translation_zero hd he (by decide) (ht C hc).1 (ht R hr).1
  have h₁₆ := translation_zero hd he (by decide) (ht C hc).2 (ht R hr).2
  have hn : n ≡ 0 [ZMOD ((144:ℕ):ℤ)] := by
    unfold Int.ModEq at *
    omega
  let a' := (a%144).toNat
  have ha : (a':ℤ) ≡ a [ZMOD ((144:ℕ):ℤ)] := by
    unfold Int.ModEq a'
    omega
  refine ⟨a',mem_range.mpr (by unfold a'; omega),?_⟩
  rw [←he,affine,affine]
  refine image_congr fun c hcs => ?_
  refine Prod.ext ?_ rfl
  have hp : 0 < c.2 := by have := ((four_valid hc).1 c hcs).1; omega
  have hm : (c.2:ℤ) ∣ ((144:ℕ):ℤ) :=
    Nat.cast_dvd_cast ((divides_period hcs).trans (four_valid hc).period_dvd)
  apply Int.ofNat_injective
  change ((act a' 0 c).1:ℤ) = ((act a n c).1:ℤ)
  rw [act_residue _ _ hp,act_residue a n hp]
  exact ((ha.of_dvd hm).mul_right c.1).add (hn.symm.of_dvd hm)

theorem four_distinct {C R : Code} (hc : C ∈ four) (hr : R ∈ four)
    (he : Equivalent C.toFinset R.toFinset) : C = R := by
  have hu : ∀ C ∈ four, ∀ R ∈ four, C ≠ R →
      ∀ a ∈ range 144, affine (a:ℤ) 0 C.toFinset ≠ R.toFinset := by decide +kernel
  obtain ⟨a,ha,h⟩ := four_scaled hc hr he
  exact Classical.byContradiction fun hn => hu C hc R hr hn a ha h

theorem proposition_3_2 :
    four.Nodup ∧ four.length = 4 ∧ (∀ C ∈ four, Large C.toFinset) ∧
      ∀ S : System, Large S → ∃! C, C ∈ four ∧ Equivalent S C.toFinset := by
  refine ⟨by decide,by decide,fun _ h => four_valid h,fun S h => ?_⟩
  obtain ⟨C,hC,he⟩ := four_exhaustive h
  refine ⟨C,⟨hC,he⟩,?_⟩
  rintro R ⟨hR,hu⟩
  exact four_distinct hR hC (Equivalent.trans (four_valid hR).1 (Equivalent.symm h.1 hu) he)

end Early.Cover
