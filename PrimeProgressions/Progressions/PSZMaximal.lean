import Progressions.PSZChain
import Progressions.PSZCompactScale
import Progressions.PSZMixReturn

open MeasureTheory Set Filter MeasurableSpace Polynomial
open scoped ENNReal NNReal
noncomputable section
namespace Progressions.PSZ
variable {Ω R : Type} {b : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [CommRing R]

/-! The second proposition of Bergelson--Leibman §3.4. We keep factors on
one underlying space. The positive mean is allowed to depend on the event
and on the finite family of polynomials. -/

structure System (R : Type) [CommRing R] (μ : Measure Ω) where
  move : R → Ω → Ω
  zero : ∀ x, move 0 x = x
  add : ∀ g h x, move (g+h) x = move g (move h x)
  inv : ∀ g, MeasurePreserving (move g) μ μ

namespace System
variable (S : System R μ) {ι : Type} [Fintype ι]

variable (b) in
def Stable : Prop :=
  b ≤ m ∧ ∀ g, Measurable[b,b] (S.move g)

def hit (A : Set Ω) (v : ι → R) : Set Ω :=
  ⋂ i, S.move (v i) ⁻¹' A

variable (b) in
def SZP : Prop :=
  S.Stable b ∧ ∀ E : Set Ω, MeasurableSet[b] E → 0 < μ.real E →
    ∀ (I : Type) [Fintype I] (P : I → R[X]), (∀ i, (P i).eval 0 = 0) →
    Relative.Lower (fun n => μ.real (S.hit E (fun i => (P i).eval (n:R))))

omit [IsProbabilityMeasure μ] in
lemma stable_sup {c : Set (MeasurableSpace Ω)} (hc : ∀ b ∈ c, S.Stable b) :
    S.Stable (sSup c) := by
  refine ⟨sSup_le (fun b hb => (hc b hb).1), fun g => measurable_iff_le_map.mpr
    (sSup_le fun b hb => le_trans (measurable_iff_le_map.mp ((hc b hb).2 g))
      (map_mono (le_sSup hb)))⟩

omit [IsProbabilityMeasure μ] in
lemma hit_measurable (hs : S.Stable b) {A : Set Ω} (hA : MeasurableSet[b] A) (v : ι → R) :
    MeasurableSet[b] (S.hit A v) :=
  MeasurableSet.iInter fun _ => hs.2 _ hA

omit [IsProbabilityMeasure μ] in
lemma hit_diff_le (hs : S.Stable b) {E A : Set Ω} (hE : MeasurableSet[m] E)
    {ε : ℝ} (hd : DenseOn (m:=m) μ b E A ε) (v : ι → R) (i : ι) :
    μ.real (S.hit A v \ S.move (v i) ⁻¹' E) ≤ ε * μ.real (S.hit A v) := by
  have ha := S.hit_measurable hs hd.1 v
  have hb : MeasurableSet[m] (S.hit A v) := hs.1 _ ha
  let g := v i
  have hsub : S.move (-g) ⁻¹' S.hit A v ⊆ A := by
    intro x hx
    have hy := mem_iInter.mp hx i
    change S.move g (S.move (-g) x) ∈ A at hy
    rwa [← S.add,add_neg_cancel,S.zero] at hy
  have he : S.move (-g) ⁻¹' (S.move g ⁻¹' E) = E := by
    ext x
    simp [Set.mem_preimage,← S.add,S.zero]
  rw [← (S.inv (-g)).measureReal_preimage (hb.diff
      ((S.inv (v i)).measurable hE)).nullMeasurableSet,
    ← (S.inv (-g)).measureReal_preimage hb.nullMeasurableSet,preimage_sdiff,he]
  exact hd.2.2 _ hsub (hs.2 _ ha)

lemma hit_le (hs : S.Stable b) {E A : Set Ω} (hE : MeasurableSet[m] E)
    {ε : ℝ} (hd : DenseOn (m:=m) μ b E A ε)
    (v : ι → R) (he : (Fintype.card ι : ℝ) * ε ≤ 1/2) :
    μ.real (S.hit A v) ≤ 2 * μ.real (S.hit E v) := by
  let F i := S.hit A v \ S.move (v i) ⁻¹' E
  have hsub : S.hit A v ⊆ S.hit E v ∪ ⋃ i, F i := by
    intro x hx
    by_cases hy : x ∈ S.hit E v
    · exact .inl hy
    obtain ⟨i,hi⟩ := not_forall.mp (mt mem_iInter.mpr hy)
    exact .inr (mem_iUnion.mpr ⟨i,hx,hi⟩)
  have h := (measureReal_mono (μ:=μ) hsub).trans (measureReal_union_le _ _)
  have hsum := (measureReal_iUnion_fintype_le (μ:=μ) F).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => S.hit_diff_le hs hE hd v i))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc] at hsum
  linarith [hsum.trans (mul_le_mul_of_nonneg_right he measureReal_nonneg)]


lemma szp_sup {c : Set (MeasurableSpace Ω)}
    (hc : ∀ b ∈ c, S.SZP b) (hc' : IsChain (· ≤ ·) c) (hn : c.Nonempty) :
    S.SZP (sSup c) := by
  have hs := S.stable_sup (c:=c) fun b hb => (hc b hb).1
  refine ⟨hs,?_⟩
  intro E hE hp I hI P hP
  let ε := 1 / (2 * ((Fintype.card I:ℝ) + 1))
  have he : 0 < ε := by unfold ε; positivity
  have hle : (Fintype.card I:ℝ) * ε ≤ 1/2 := by
    rw [show ε = _ from rfl,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨b,hb,A,hA⟩ := dense_on_chain hc' hn hs.1 hE hp he
  obtain ⟨a,ha,K,hK⟩ := (hc b hb).2 A hA.1 hA.2.1 I P hP
  refine ⟨a/2,by positivity,K,fun N hN => ?_⟩
  have hi := (hK N hN).trans (div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s:=Finset.Icc 1 N) (fun n _ =>
      S.hit_le (m:=m) (hc b hb).1 (hs.1 E hE) hA (fun i => (P i).eval (n:R)) hle))
      (by positivity))
  rw [← Finset.mul_sum,mul_div_assoc] at hi
  linarith

lemma szp_bot : S.SZP ⊥ := by
  refine ⟨⟨bot_le,fun g => measurable_iff_le_map.mpr bot_le⟩,?_⟩
  intro E hE hp I hI P _
  rcases measurableSet_bot_iff.mp hE with rfl | rfl
  · simp at hp
  refine ⟨1,one_pos,1,fun N hN => ?_⟩
  have hpos : (0:ℝ) < N := by exact_mod_cast hN
  simp [hit,Nat.card_Icc,div_self hpos.ne']

/-- A maximal invariant factor satisfying polynomial multiple recurrence.
This is the second proposition in Bergelson--Leibman §3.4. -/
theorem maximal_szp : ∃ b, Maximal (fun a => S.SZP (m:=m) a) b := by
  obtain ⟨b,_,hb⟩ := zorn_le_nonempty₀ {b | S.SZP (m:=m) b}
    (fun c hc h y hy => ⟨sSup c, S.szp_sup (m:=m) (fun _ hb => hc hb) h ⟨y,hy⟩,
       fun _ hz => le_sSup hz⟩) ⊥ S.szp_bot
  exact ⟨b,hb⟩


end System

/-- Complete a factor within the ambient sigma algebra. -/
abbrev sat (μ : Measure Ω) (u : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet[m] E ∧ ∃ B, MeasurableSet[u] B ∧ E =ᵐ[μ] B
  measurableSet_empty := ⟨@MeasurableSet.empty Ω m,∅,@MeasurableSet.empty Ω u,.rfl⟩
  measurableSet_compl E h := by
    obtain ⟨hE,B,hB,he⟩ := h
    refine ⟨hE.compl,Bᶜ,hB.compl,?_⟩
    filter_upwards [he] with x hx
    exact congrArg Not hx
  measurableSet_iUnion F h := by
    choose B hB he using fun n => (h n).2
    refine ⟨MeasurableSet.iUnion fun n => (h n).1,⋃ n, B n,MeasurableSet.iUnion hB,?_⟩
    filter_upwards [ae_all_iff.mpr he] with x hx
    exact propext (mem_iUnion.trans ((exists_congr fun i => Iff.of_eq (hx i)).trans
      mem_iUnion.symm))

namespace System
variable (S : System R μ)

omit [IsProbabilityMeasure μ] in
theorem szp_sat (hb : S.SZP b) : S.SZP (sat μ b) := by
  refine ⟨⟨fun _ h => h.1,?_⟩,?_⟩
  · intro g E h
    obtain ⟨hE,B,hB,he⟩ := h
    exact ⟨(S.inv g).measurable hE,S.move g ⁻¹' B,hb.1.2 g hB,
       (S.inv g).quasiMeasurePreserving.preimage_ae_eq he⟩
  · intro E h hp I hI P hP
    obtain ⟨_,B,hB,he⟩ := h
    rw [measureReal_congr he] at hp
    have eq (v : I → R) : μ.real (S.hit E v) = μ.real (S.hit B v) :=
      measureReal_congr (EventuallyEq.iInter fun i =>
        (S.inv (v i)).quasiMeasurePreserving.preimage_ae_eq he)
    simp_rw [eq]
    exact hb.2 B hB hp I P hP

omit [IsProbabilityMeasure μ] in
theorem maximal_sat (hb : Maximal (fun a => S.SZP (m:=m) a) b) : sat μ b = b :=
  hb.eq_of_le (S.szp_sat hb.1) (fun E hE => ⟨hb.1.1.1 E hE,E,hE,.rfl⟩) |>.symm

end System
end Progressions.PSZ

