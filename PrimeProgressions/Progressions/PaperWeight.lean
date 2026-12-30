import Progressions.Checked
import Mathlib.Data.Fin.Rev

/-!
# Active weight matrices in the standard coordinates

For (3.16) we compute the weights in the standard coordinate basis.
The shifts themselves are unchanged. Rows and columns are stored in
increasing order. Thus column `k : Fin D` records degree `k.val + 1`.
The comparison starts at the largest row and then at its largest degree.

Only the last row can contribute to a translated system in general position.
Even when the schedule uses a different coordinate, counting its leading
classes gives exactly the same cardinality, by applying (3.7) to differences
of two nodes of the same degree.
-/

open Finset Polynomial
noncomputable section
namespace Progressions.PET
open scoped Classical

variable {ι κ : Type} {n d D : ℕ}

abbrev PaperMatrix (d D : ℕ) := Fin d → Fin D → ℕ

/-- Nodes in row j of (3.16) and degree k+1. The finset s contains exactly
the active nodes. Constants, including zero, have natural degree zero. -/
def paperRow (s : Finset ι) (p : ι → Y d) (j : Fin d) (k : ℕ) : Finset ι :=
  s.filter fun b => (p b j).natDegree = k + 1 ∧
    ∀ j' : Fin d, j < j' → (p b j').natDegree = 0

/-- The image removes repetitions of the same leading coefficient. -/
def paperMatrix (D : ℕ) (s : Finset ι) (p : ι → Y d) : PaperMatrix d D :=
  fun j k => ((paperRow s p j k.val).image fun b => (p b j).coeff (k.val+1)).card

/-- The weight with respect to a given pivot, as in (3.17). -/
def paperWeight (D : ℕ) (s : Finset ι) (p : ι → Y d) (a : ι) : PaperMatrix d D :=
  paperMatrix D s (fun b => p b - p a)

/-- Reversed lexicographic order of the rows and, within a row, of the columns. -/
def PaperLT (A B : PaperMatrix d D) : Prop :=
  ∃ j k, A j k < B j k ∧
    ∀ j' k', j < j' ∨ (j = j' ∧ k < k') → A j' k' = B j' k'

/-- The degree condition in (3.7), with natural degrees, sufficient for weights. -/
def CommonDegrees (p : ι → Y d) : Prop :=
  ∀ x y : ι, ∀ i j : Fin d, ((p x - p y) i).natDegree = ((p x - p y) j).natDegree

theorem System.commonDegrees {p : ι → Y d} (hp : System n p) : CommonDegrees p :=
  fun x y => (hp x y).common

theorem CommonDegrees.row_zero {p : ι → Y d} (hp : CommonDegrees p)
    (s : Finset ι) (a : ι) {j l : Fin d} (hjl : j < l) :
    paperWeight D s p a j = 0 := by
  funext k
  have he : paperRow s (fun b => p b - p a) j k.val = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro b _ hb
    have hz := hb.2 l hjl
    exact Nat.succ_ne_zero _ (hb.1.symm.trans ((hp b a j l).trans hz))
  simp [paperWeight,paperMatrix,he]

/-- The last coordinate is unrestricted by the later-coordinate test. -/
theorem paperWeight_last (s : Finset ι) (p : ι → Y d) (a : ι) (l : Fin d)
    (hl : ∀ j, j ≤ l) (k : Fin D) :
    paperWeight D s p a l k = (levels s (projected p l a) (k.val+1)).card := by
  have hrow : paperRow s (fun b => p b - p a) l k.val =
      s.filter (fun b => (projected p l a b).natDegree = k.val + 1) := by
    apply filter_congr
    intro b _
    exact and_iff_left (fun j hj => (not_lt_of_ge (hl j) hj).elim)
  unfold paperWeight paperMatrix
  rw [hrow]
  rfl

/-- For two nodes of bounded degree k+1, equality of their top coefficients
in one coordinate implies equality in all coordinates. -/
theorem CommonDegrees.same_class {p : ι → Y d} (hp : CommonDegrees p)
    (a b c : ι) (i j : Fin d) {k : ℕ}
    (hb : (projected p i a b).natDegree ≤ k+1)
    (hc : (projected p i a c).natDegree ≤ k+1)
    (he : (projected p i a b).coeff (k+1) = (projected p i a c).coeff (k+1)) :
    (projected p j a b).coeff (k+1) = (projected p j a c).coeff (k+1) := by
  have hdiff (u : Fin d) :
      projected p u a b - projected p u a c = (p b - p c) u := by
    simp [projected]
  have hdeg : ((p b - p c) i).natDegree ≤ k := by
    rw [← hdiff]
    apply dropDegree ((natDegree_sub_le _ _).trans (max_le hb hc))
    exact (coeff_sub _ _ _).trans (sub_eq_zero.mpr he)
  apply sub_eq_zero.mp
  rw [← coeff_sub,hdiff]
  exact coeff_eq_zero_of_natDegree_lt (by rw [hp b c j i]; exact Nat.lt_succ_of_le hdeg)

/-- Counting classes in one projection is equivalent to counting full
vectors of coefficients. In particular the count is independent of the
coordinate used by the scalar schedule. -/
theorem CommonDegrees.card_levels {p : ι → Y d} (hp : CommonDegrees p)
    (s : Finset ι) (a : ι) (i j : Fin d) (k : ℕ) :
    (levels s (projected p i a) (k+1)).card =
      (levels s (projected p j a) (k+1)).card := by
  let S := s.filter fun b => (projected p i a b).natDegree = k+1
  let F := fun (b : ι) (l : Fin d) => (projected p l a b).coeff (k+1)
  have hfilter (l : Fin d) :
      (s.filter fun b => (projected p l a b).natDegree = k+1) = S := by
    apply filter_congr
    intro b _
    unfold projected
    rw [hp b a l i]
  have hcount (l : Fin d) :
      (levels s (projected p l a) (k+1)).card = (S.image F).card := by
    have hinj : Set.InjOn (fun v : Fin d → R => v l) (S.image F : Finset _) := by
      intro u hu v hv huv
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
      rw [← hfilter l] at hb hc
      funext z
      exact hp.same_class a b c l z (mem_filter.mp hb).2.le (mem_filter.mp hc).2.le huv
    have hcard := card_image_of_injOn hinj
    rw [image_image] at hcard
    rw [levels,hfilter l]
    exact hcard
  exact (hcount i).trans (hcount j).symm

theorem CommonDegrees.last_rank {p : ι → Y d} (hp : CommonDegrees p)
    (s : Finset ι) (a : ι) (l : Fin d) (hl : ∀ j, j ≤ l) (i : Fin d) :
    (fun k : Fin D => paperWeight D s p a l k.rev) = rank D s (projected p i a) := by
  funext k
  rw [paperWeight_last _ _ _ _ hl,hp.card_levels s a l i,rank,Fin.val_rev]
  rw [show D - (k.val + 1) + 1 = D - k.val by omega]

theorem paperLT_wellFounded (d D : ℕ) : WellFounded (@PaperLT d D) := by
  let col := fun u v : Fin D → ℕ => Pi.Lex (· > ·) (fun {_} (a b : ℕ) => a < b) u v
  have hcol : WellFounded col :=
    Pi.Lex.wellFounded (fun i j : Fin D => i > j) (fun _ => Nat.lt_wfRel.wf)
  have hrow : WellFounded (Pi.Lex (fun i j : Fin d => i > j) (fun {_} => col)) :=
    Pi.Lex.wellFounded (fun i j : Fin d => i > j) (fun _ => hcol)
  apply hrow.mono
  rintro A B ⟨j,k,hlt,he⟩
  exact ⟨j,fun i hi => funext (fun l => he i l (.inl hi)),k,
    fun l hl => he j l (.inr ⟨rfl,hl⟩),hlt⟩

/-- For matrices supported in the last row, (3.17) is exactly the
lexicographic comparison used by the PET budget. -/
theorem paperLT_last_iff (A B : PaperMatrix d D) (l : Fin d) (hl : ∀ j, j ≤ l)
    (hA : ∀ j, j < l → A j = 0) (hB : ∀ j, j < l → B j = 0) :
    PaperLT A B ↔ WeightLT D (fun k => A l k.rev) (fun k => B l k.rev) := by
  constructor
  · rintro ⟨j,k,hk,he⟩
    have h : j = l := (hl j).eq_of_not_lt fun hlt => by
      rw [hA j hlt,hB j hlt] at hk
      exact lt_irrefl _ hk
    subst j
    exact ⟨k.rev,fun k' hk' => he l _ (.inr ⟨rfl,Fin.lt_rev_iff.mp hk'⟩),by simpa⟩
  rintro ⟨k,he,hk⟩
  refine ⟨l,k.rev,hk,?_⟩
  rintro j k' (hj|⟨rfl,h⟩)
  · exact (not_lt.mpr (hl j) hj).elim
  simpa only [Fin.rev_rev] using he k'.rev (Fin.rev_lt_iff.mp h)

/-- The two systems need not have the same nodes. The two scalar
projections can also be chosen independently. -/
theorem paperWeight_lt_iff_rank {p : ι → Y d} {q : κ → Y d}
    (hp : CommonDegrees p) (hq : CommonDegrees q)
    (s : Finset ι) (u : Finset κ) (a : ι) (b : κ) (i j : Fin d) :
    PaperLT (paperWeight D u q b) (paperWeight D s p a) ↔
      WeightLT D (rank D u (projected q j b)) (rank D s (projected p i a)) := by
  let l := (univ : Finset (Fin d)).max' ⟨i,mem_univ i⟩
  have hl : ∀ v, v ≤ l := fun v => le_max' _ _ (mem_univ v)
  rw [paperLT_last_iff _ _ l hl (fun _ h => hq.row_zero u b h) (fun _ h => hp.row_zero s a h),
      hp.last_rank s a l hl i,hq.last_rank u b l hl j]

/-- (3.7) gives the very same active copies whichever coordinate is used. -/
theorem CommonDegrees.live_eq {p : ι → Y d} (hp : CommonDegrees p)
    (s : Finset ι) (a : ι) (i j : Fin d) :
    live s (projected p i a) = live s (projected p j a) := by
  unfold live
  congr 1
  apply filter_congr
  intro b _
  unfold projected
  rw [hp b a i j]

/-- The old pivot stays at zero. It no longer contributes an active
factor, but can still serve as the reference point for this comparison. -/
theorem paperWeight_double {p : ι → Y d} (hp : System n p) (D : ℕ)
    (s : Finset ι) (a : ι) (i : Fin d) :
    paperWeight D (live s (projected p i a)) (double n p a id) (a,false) =
      paperWeight D s p a := by
  let l := (univ : Finset (Fin d)).max' ⟨i,mem_univ i⟩
  have hl : ∀ v, v ≤ l := fun v => le_max' _ _ (mem_univ v)
  funext j
  rcases (hl j).eq_or_lt with rfl|hj
  · funext k
    rw [paperWeight_last _ _ _ _ hl,paperWeight_last _ _ _ _ hl,
      hp.commonDegrees.live_eq s a i l]
    have hc : projected (double n p a id) l (a,false) = copies n (projected p l a) := by
      funext x
      simp [projected, double,shift,copies]
    rw [hc,copy_levels _ _ _ (Nat.succ_pos _)]
  rw [(hp.double_step a id).commonDegrees.row_zero _ _ hj,hp.commonDegrees.row_zero _ _ hj]

/-- Equation (3.17) for the actual translated doubled system, obtained
by the previously verified scalar descent. -/
theorem paperWeight_descend {p : ι → Y d} (hp : System n p)
    (s : Finset ι) (a : ι) (i : Fin d) (b : ι × Bool)
    (hb : b ∈ live s (projected p i a))
    (hm : ∀ c ∈ live s (projected p i a),
      (copies n (projected p i a) b).natDegree ≤ (copies n (projected p i a) c).natDegree)
    (hu : (copies n (projected p i a) b).natDegree ≤ D) :
    PaperLT (paperWeight D (live s (projected p i a)) (double n p a id) b)
      (paperWeight D s p a) := by
  apply (paperWeight_lt_iff_rank hp.commonDegrees (hp.double_step a id).commonDegrees
    _ _ _ _ i i).mpr
  exact descend D n s (projected p i a) b hb hm hu


/-- The pivot class is the only class removed at its degree.
The reverse inequality complements the strict decrease in `fewer`. -/
theorem paper_class_count (s : Finset ι) (p : ι → Polynomial R) (a : ι)
    (ha : a ∈ s) (hm : ∀ b ∈ s, (p a).natDegree ≤ (p b).natDegree)
    (hpos : 0 < (p a).natDegree) :
    let k := (p a).natDegree
    (levels s (based p a) k).card + 1 = (levels s p k).card := by
  let k := (p a).natDegree
  let z := (p a).coeff k
  have hz : z ∈ levels s p k := mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩,rfl⟩
  have hle : ((levels s p k).erase z).card ≤ (levels s (based p a) k).card := by
    apply card_le_card_of_injOn (fun v : R => v-z)
    · intro y hy
      obtain ⟨hne,hmem⟩ := mem_erase.mp hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hmem
      obtain ⟨hbs,he⟩ := mem_filter.mp hb
      have hc : (based p a b).coeff k = (p b).coeff k - z := coeff_sub _ _ _
      have hdeg : (based p a b).natDegree = k :=
        le_antisymm ((natDegree_sub_le _ _).trans (max_le he.le le_rfl))
          (le_natDegree_of_ne_zero (hc.symm ▸ sub_ne_zero.mpr hne))
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hbs,hdeg⟩,hc⟩
    · intro u _ v _ huv
      exact sub_left_inj.mp huv
  exact le_antisymm (fewer s p a ha hm hpos)
    ((card_erase_add_one hz).symm.le.trans (Nat.succ_le_succ hle))

/-- At the exact entry selected in the proof of Proposition 3.1 the weight
decreases by one. Every entry above it in the prescribed order is unchanged.
Here l is the last row and k indexes the minimum positive degree k+1. -/
theorem paperWeight_one_class {p : ι → Y d} (hp : System n p)
    (s : Finset ι) (a : ι) (i : Fin d) (b : ι × Bool)
    (hb : b ∈ live s (projected p i a))
    (hm : ∀ c ∈ live s (projected p i a),
      (copies n (projected p i a) b).natDegree ≤ (copies n (projected p i a) c).natDegree)
    (l : Fin d) (hl : ∀ j, j ≤ l) (k : Fin D)
    (hk : (copies n (projected p i a) b).natDegree = k.val + 1) :
    let A := paperWeight D (live s (projected p i a)) (double n p a id) b
    let B := paperWeight D s p a
    A l k + 1 = B l k ∧ ∀ j k', l < j ∨ (l = j ∧ k < k') → A j k' = B j k' := by
  let q := projected p i a
  let u := live s q
  let f := copies n q
  let A := paperWeight D u (double n p a id) b
  let B := paperWeight D s p a
  have hA (j : Fin D) : A l j = (levels u (based f b) (j.val+1)).card := by
    unfold A
    rw [paperWeight_last _ _ _ _ hl,(hp.double_step a id).commonDegrees.card_levels u b l i]
    rfl
  have hB (j : Fin D) : B l j = (levels u f (j.val+1)).card := by
    unfold B
    rw [paperWeight_last _ _ _ _ hl,hp.commonDegrees.card_levels s a l i]
    exact congrArg Finset.card (copy_levels (n:=n) s q (j.val+1) (Nat.succ_pos _)).symm
  change A l k + 1 = B l k ∧ _
  constructor
  · rw [hA,hB,← hk]
    exact paper_class_count u f b hb hm (hk.symm ▸ Nat.succ_pos _)
  rintro j k' (hj|⟨rfl,hgt⟩)
  · exact (not_lt.mpr (hl j) hj).elim
  change A l k' = B l k'
  rw [hA,hB,higher _ _ _ _ (hk.trans_lt (Nat.succ_lt_succ hgt))]


/-- A record of the pivot choices and of (3.17) at every doubling. Even the
terminal family stores its reference node, so the last comparison is meaningful.
The active node farthest from the distinguished one is selected among the
minimum-degree copies at each noninitial stage. -/
inductive PaperSchedule (D : ℕ) (i : Fin d) :
    ℕ → {ι : Type} → Finset ι → (ι → Y d) → ι → ι → ℕ → Prop
  | finish {n : ℕ} {ι : Type} {s : Finset ι} {p : ι → Y d} {r a : ι} :
    r ∈ s → Extreme s (fun x => p x i) r a → System n p →
    (∀ x ∈ s, ∀ j, (projected p j r x).natDegree ≤ 1) →
    PaperSchedule D i n s p r a 0
  | step {n l : ℕ} {ι : Type} {s : Finset ι} {p : ι → Y d} {r a : ι} (b : ι × Bool) :
    r ∈ s → Extreme s (fun x => p x i) r a → System n p →
    1 < (projected p i a r).natDegree →
    b ∈ live s (projected p i a) →
    (∀ c ∈ live s (projected p i a),
      (copies n (projected p i a) b).natDegree ≤ (copies n (projected p i a) c).natDegree) →
    PaperLT (paperWeight D (live s (projected p i a)) (double n p a id) b)
      (paperWeight D s p a) →
    PaperSchedule D i (n+2) (live s (projected p i a)) (double n p a id) (r,false) b l →
    PaperSchedule D i n s p r a (l+1)

/-- Forgetting the comparison witnesses gives the schedule consumed by
the previously checked separation and terminal-slope proofs. -/
theorem PaperSchedule.toSchedule {i : Fin d} {l : ℕ} {s : Finset ι} {p : ι → Y d} {r a : ι}
    (hs : PaperSchedule D i n s p r a l) : Schedule i n s p r l := by
  induction hs with
  | finish hr _ hp ht => exact .finish hr hp ht
  | step _ hr he hp hn _ _ _ _ ih => exact .step _ hr he.1 hn hp ih

/-- The bounded descent of Proposition 3.1 with its explicit comparison
of paper matrices. The next pivot is chosen using exactly the tie-breaking
rule in `choose`; the same witness also strictly decreases the scalar fuel. -/
theorem paper_schedule_aux (i : Fin d) (m : ℕ) {n : ℕ}
    {ι : Type} (s : Finset ι) (p : ι → Y d) (r a : ι)
    (hp : System n p) (ha : Extreme s (fun x => p x i) r a)
    (hm : Maximal s (projected p i a) r D)
    (hf : fuel D s (projected p i a) ≤ m) :
    ∃ l ≤ m, PaperSchedule D i n s p r a l := by
  let q := projected p i a
  by_cases ht : 1 < (q r).natDegree
  · have hr : (r,false) ∈ live s q :=
      mem_product.mpr ⟨mem_filter.mpr ⟨hm.1,by dsimp;omega⟩,mem_univ _⟩
    have htop (x) (hx : x ∈ live s q) :
        (copies n q x).natDegree ≤ (copies n q (r,false)).natDegree := by
      rw [copies_deg,copies_deg]
      exact hm.2.2 _ (mem_filter.mp (mem_product.mp hx).1).1
    obtain ⟨b,he,hmin⟩ := choose _ _ _ hr htop
    have hu : (copies n q (r,false)).natDegree ≤ D := by rw [copies_deg]; exact hm.2.1
    have hb := (htop b he.1).trans hu
    have hmax : Maximal (live s q) (based (copies n q) b) (r,false) D :=
      ⟨hr,(natDegree_sub_le _ _).trans (max_le hu hb),normalize _ _ _ _ he⟩
    have hdrop := fuel_drop D n s q b he.1 hmin hb
    have hlt := hdrop.trans_le hf
    have hmat := paperWeight_descend hp s a i b he.1 hmin hb
    obtain ⟨l,hl,hh⟩ := paper_schedule_aux i (m-1) (live s q) (double n p a id)
      (r,false) b (hp.double_step a id) he hmax (Nat.le_sub_one_of_lt hlt)
    exact ⟨l+1,by omega,.step b hm.1 ha hp ht he.1 hmin hmat hh⟩
  refine ⟨0,Nat.zero_le _,.finish hm.1 ha hp ?_⟩
  intro x hx j
  unfold projected
  rw [(hp x r).common j i,← sub_sub_sub_cancel_right (p x) (p r) (p a),Pi.sub_apply]
  exact (natDegree_sub_le _ _).trans (max_le
    ((hm.2.2 x hx).trans (not_lt.mp ht)) (not_lt.mp ht))
termination_by m
decreasing_by omega

theorem paper_schedule (i : Fin d) (s : Finset ι) (p : ι → Y d) (r : ι)
    (hp : System n p) (hr : r ∈ s)
    (hD : ∀ b ∈ s, ((p r - p b) i).natDegree ≤ D) :
    ∃ a, ∃ l ≤ uniformBound D s.card (fun x => 2*x), PaperSchedule D i n s p r a l := by
  obtain ⟨a,ha,he⟩ := exists_max_image s (fun b => ((p r - p b) i).natDegree) ⟨r,hr⟩
  have hh : Extreme s (fun b => p b i) r a := ⟨ha,he⟩
  exact ⟨a,paper_schedule_aux i _ s p r a hp hh ⟨hr,hD a ha,normalize _ _ _ _ hh⟩
    (potential_le_uniformBound _ _ le_rfl (rank_le _ _ _))⟩

/-- A single bounded choice of doublings supplies both (3.17) in the
paper's coordinate convention and the terminal assertions of Lemma 3.2.
The input degree bound is imposed before the W-trick. -/
theorem paper_schedule_and_checked {k W : ℕ} (i : Fin d) (P : Family d k)
    (hz : Vanishes P) (hg : generalPosition P) (hi : Function.Injective P) (r : Fin k)
    (hw : 0 < W) (hp : ∀ b, (P r i - P b i).natDegree ≤ D) :
    ∃ a, ∃ l ≤ uniformBound D k (fun x => 2*x),
      PaperSchedule D i 0 univ (initial P W) r a l ∧ Checked i 0 univ (initial P W) r l := by
  have ht (b : Fin k) (_ : b ∈ (univ : Finset (Fin k))) :
      ((initial P W r - initial P W b) i).natDegree ≤ D := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    cases j with
    | zero => omega
    | succ j =>
      rw [initial_coeff,coeff_eq_zero_of_natDegree_lt ((hp b).trans_lt hj),zero_mul,map_zero]
  obtain ⟨a,l,hl,hs⟩ := paper_schedule i univ _ r (start P hg hw) (mem_univ _) ht
  rw [card_univ,Fintype.card_fin] at hl
  exact ⟨a,l,hl,hs,hs.toSchedule.checked (initial_separated P hz hg hi hw i r)⟩

end Progressions.PET
