import Early.Ramsey62Catalog
import Early.Ramsey62Shape
import Early.Ramsey62Verify00
import Early.Ramsey62Verify01
import Early.Ramsey62Verify10
import Early.Ramsey62Verify11
import Early.Ramsey62Gap

/-!
# The numerical input to Corollary 7.2 of arXiv:2108.08410v2

The bound R(3,3,3,3) ≤ 62 is due to S. Fettes, R. Kramer and
S. Radziszowski, *Ars Combinatoria* 72 (2004), 41–63. The proof here
uses their attaching sets and simultaneous extensions, followed by
Kramer's global argument (*The classical Ramsey number R(3,3,3,3) ≤ 62,
the global arguments*, §3).

The finite checks are organized as follows.

* Ramsey62K15 and Ramsey62K16 supply the three-color classifications.
* Ramsey62Degrees gives the pair of full neighborhoods in FKR, Theorem 3.2.
* Ramsey62Pentagon and Ramsey62Seen describe the two pentagons at a
  vertex of the intersection, for each of its critical colors.
* Ramsey62Mask and Ramsey62Cover use their intersection sizes to sieve
  the possible attaching sets. The two templates give 7 and 18 representatives.
* Ramsey62Placements and Ramsey62Reduced match the two copies of the
  attaching set. We retain both orders of the templates. The four lists
  have 7, 24, 11 and 50 matchings.
* Ramsey62Verify00 through Ramsey62Verify11 check incompatible partial
  extensions on at most four vertices, or the local conclusions used by
  Kramer. This avoids the further extension beyond the attaching set in
  FKR, Proposition 5.5. All verification is in the kernel.
* Ramsey62Triple and Ramsey62Global complete the global argument.

The labels of U and T follow the template description accompanying
M. Tatarevic, arXiv:2610.36648v2, §2.1. There is no dependency on the
external SAT exclusions in that work.
-/

namespace Early.Ramsey.FKR
open Code

theorem checked {t u : Bool} (m : Layout) (hm : m ∈ reduced t u) :
    ∃ g, check t u m g = true := by
  cases t <;> cases u
  · exact verified00 m hm
  · exact verified01 m hm
  · exact verified10 m hm
  exact verified11 m hm

theorem local_law {c : Host} (h : Good c) : LocalLaw c := by
  have hc := catalog h
  intro i x y p
  let φ : D ↪ C := ⟨i.succAbove,Fin.succAbove_right_injective⟩
  have hφ : ∀ j, φ j ≠ i := i.succAbove_ne
  obtain ⟨_,⟨L⟩⟩ := hc.chart p.fst hφ
  obtain ⟨_,⟨R⟩⟩ := hc.chart p.snd hφ
  obtain ⟨ψ,L',R',m,hm,hr⟩ := normalized_match L R (left_eligible h hc p L R)
  obtain ⟨R'',w,hw,hf⟩ := reduce_layout L' R' hm hr
  obtain ⟨g,hg⟩ := checked w hw
  exact ⟨_,_,_,shape_survives h hc hf hw (checked_implies h hc hf g hg)⟩

theorem no_host (c : Host) : ¬ Good c := fun h => global_argument h (local_law h)

theorem ramsey62 : number 4 3 (by decide) ≤ 62 := numerical_of_no_host no_host

theorem four_le_gap : 4 ≤ deficit := four_le_deficit ramsey62

end Early.Ramsey.FKR

namespace Early.Ramsey

theorem corollary_7_2_explicit {d : ℕ} (hd : 2 ≤ d) :
    DiagonalUpper d ((3+Real.exp 1)/2 - 1/12) :=
  FKR.numerical_corollary_7_2 FKR.ramsey62 hd

end Early.Ramsey
