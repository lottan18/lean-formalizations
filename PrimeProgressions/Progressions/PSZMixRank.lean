import Progressions.Budget
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Order.Filter.AtTopBot.Finite
open Filter Finset Polynomial
open scoped Classical
noncomputable section
namespace Progressions.PSZ.Mix
variable {R : Type*} [CommRing R]

/-! PET descent for weak mixing. Coefficients may belong to the coordinatewise
ring of any finite integer lattice. The shift parameter is an actual integer,
so collisions have to be removed before grouping linear factors. -/

def shift (h : R) (p : R[X]) : R[X] := taylor h p - C (p.eval h)

@[simp] theorem shift_zero_coeff (h : R) (p : R[X]) : (shift h p).coeff 0 = 0 := by
  simp [shift,taylor_coeff_zero]

theorem shift_eval (a : R) (p : R[X]) (x : R) :
    eval x (shift a p) = eval (x+a) p - eval a p := by
  simp [shift,taylor_eval]

theorem shift_inv (h : R) {p : R[X]} (hp : p.coeff 0 = 0) :
    shift (-h) (shift h p) = p := by
  simp [shift,taylor_taylor,taylor_eval, ← coeff_zero_eq_eval_zero,hp]

theorem shift_deg (h : R) {p : R[X]} (hp : 0 < p.natDegree) :
    (shift h p).natDegree = p.natDegree := by
  rw [shift,natDegree_sub_eq_left_of_natDegree_lt,natDegree_taylor]
  simpa using hp

theorem shift_top (h : R) {p : R[X]} (hp : 0 < p.natDegree) :
    (shift h p).coeff p.natDegree = p.coeff p.natDegree := by
  rw [shift,coeff_sub,coeff_C_of_ne_zero hp.ne',sub_zero,coeff_taylor_natDegree,coeff_natDegree]

theorem shift_linear (h : R) {p : R[X]} (hp : p.natDegree = 1) (hz : p.coeff 0 = 0) :
    shift h p = p := by
  ext k
  rcases k with _|_|k
  · rw [shift_zero_coeff,hz]
  · simpa [hp] using shift_top h (p:=p) (by omega)
  · rw [coeff_eq_zero_of_natDegree_lt (show (shift h p).natDegree < k+2 by
      rw [shift_deg h (by omega)]; omega),coeff_eq_zero_of_natDegree_lt (by omega)]

theorem eval_linear {p : R[X]} (hp : p.natDegree = 1) (hz : p.coeff 0 = 0) (n : ℕ) :
    p.eval (n:R) = n • p.coeff 1 := by
  rw [eval_eq_sum_range' (show p.natDegree < 2 by omega),sum_range_succ,sum_range_one]
  simp [hz,nsmul_eq_mul,mul_comm]

private theorem shift_next (a : R) {p : R[X]} {k : ℕ} (hk : 0 < k)
    (h : p.natDegree = k+1) :
    (shift a p).coeff k = p.coeff k + (↑(k+1:ℕ):R)*p.coeff (k+1)*a := by
  rw [shift,coeff_sub,coeff_C_of_ne_zero hk.ne',sub_zero,taylor_coeff,
    eval_eq_sum_range' (show (hasseDeriv k p).natDegree < 2 from
    lt_of_le_of_lt (natDegree_hasseDeriv_le p k) (by omega)),sum_range_succ,sum_range_one]
  simp only [hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,
    pow_one,add_comm 1 k,Nat.choose_succ_self_right]

theorem shift_inj [IsAddTorsionFree R] {p : R[X]} (hp : 1 < p.natDegree) :
    Function.Injective (fun h : ℕ => shift (h:R) p) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show p.natDegree ≠ 0 by omega)
  change p.natDegree = k+1 at hk
  have hn : p.coeff (k+1) ≠ 0 := by
    rw [←hk,coeff_natDegree,leadingCoeff_ne_zero]
    intro e
    simp [e] at hp
  intro h j e
  have he := congrArg (fun q : R[X] => q.coeff k) e
  dsimp only at he
  rw [shift_next _ (by omega) hk,shift_next _ (by omega) hk] at he
  have he' := add_left_cancel he
  have heq : (h:ℤ) = (j:ℤ) := by
    apply smul_left_injective ℤ hn
    apply nsmul_right_injective (Nat.succ_ne_zero k)
    simp only [zsmul_eq_mul,Int.cast_natCast,nsmul_eq_mul]
    convert he' using 1 <;> ring
  exact_mod_cast heq

variable (s : Finset R[X])

def nonlinear := s.filter (fun p => 1 < p.natDegree)
def extra (h : ℕ) := (nonlinear s).image (shift (h:R))
def paired (h : ℕ) := s ∪ extra s h
def reduced (b : R[X]) (h : ℕ) := ((paired s h).erase b).image (fun p => p-b)

def proper (D : ℕ) := ∀ p ∈ s, p.coeff 0 = 0 ∧ 0 < p.natDegree ∧ p.natDegree ≤ D

theorem disjoint_eventually [IsAddTorsionFree R] :
    ∀ᶠ h : ℕ in atTop, Disjoint s (extra s h) := by
  have he : ∀ᶠ h : ℕ in atTop, ∀ p ∈ nonlinear s, shift (h:R) p ∉ s := by
    rw [eventually_all_finset]
    intro p hp
    let f := fun h : ℕ => shift (h:R) p
    have hf : Function.Injective f := shift_inj (mem_filter.mp hp).2
    obtain ⟨k,hk⟩ := (s.finite_toSet.preimage hf.injOn).bddAbove
    filter_upwards [eventually_gt_atTop k] with h hh
    exact fun ha => hh.not_ge (hk (show h ∈ f ⁻¹' (s : Set R[X]) from ha))
  filter_upwards [he] with h hh
  rw [disjoint_left]
  intro q hq he'
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he'
  exact hh p hp hq


variable {D : ℕ}

theorem paired_proper (hs : proper s D) (h : ℕ) : proper (paired s h) D := by
  intro q hq
  rcases mem_union.mp hq with hp|hx
  · exact hs q hp
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨_,hpos,hD⟩ := hs p (mem_filter.mp hp).1
  simp only [shift_zero_coeff,shift_deg _ hpos,true_and]
  exact ⟨hpos,hD⟩

theorem paired_min {b : R[X]} (hb : ∀ p ∈ s, b.natDegree ≤ p.natDegree) (h : ℕ) :
    ∀ q ∈ paired s h, b.natDegree ≤ q.natDegree := by
  intro q hq
  rcases mem_union.mp hq with hp|hx
  · exact hb q hp
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨hps,hdeg⟩ := mem_filter.mp hp
  rw [shift_deg _ (by omega)]
  exact hb p hps

theorem reduced_proper (hs : proper s D) {b : R[X]} (hb : b ∈ s) (h : ℕ) :
    proper (reduced s b h) D := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  obtain ⟨hne,hm⟩ := mem_erase.mp hp
  obtain ⟨h0,_,hd⟩ := paired_proper s hs h p hm
  have hz : (p-b).coeff 0 = 0 := by rw [coeff_sub,h0,(hs b hb).1,sub_self]
  refine ⟨hz,?_,(natDegree_sub_le _ _).trans (max_le hd (hs b hb).2.2)⟩
  by_contra! hneg
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hneg)
  rw [hz,map_zero,sub_eq_zero] at he
  exact hne he

def level (j : ℕ) := (s.filter (fun p => p.natDegree = j)).image (fun p => p.coeff j)

def rank (D : ℕ) (i : Fin D) := (level s (D-i.val)).card

theorem paired_level (h : ℕ) (j : ℕ) : level (paired s h) j = level s j := by
  ext a
  constructor
  · intro ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    rcases mem_union.mp hp with hb|hb
    · exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hb,he⟩,rfl⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    obtain ⟨hq,hdeg⟩ := mem_filter.mp hq
    rw [shift_deg _ (by omega)] at he
    subst j
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,rfl⟩,(shift_top _ (by omega)).symm⟩
  intro ha
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hp).1,
    (mem_filter.mp hp).2⟩,rfl⟩

theorem higher {b : R[X]} (h : ℕ) {j : ℕ} (hb : b.natDegree < j) :
    level (reduced s b h) j = level s j := by
  rw [← paired_level s h j]
  ext a
  constructor
  · intro ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have hl : b.natDegree < q.natDegree := by
      have ht := natDegree_sub_le q b
      omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hl] at he
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨(mem_erase.mp hq).2,he⟩,by
      rw [coeff_sub,coeff_eq_zero_of_natDegree_lt hb,sub_zero]⟩
  intro ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  have hl : b.natDegree < q.natDegree := by omega
  have hn : q ≠ b := by rintro rfl;omega
  refine mem_image.mpr ⟨q-b,mem_filter.mpr ⟨mem_image.mpr
    ⟨q,mem_erase.mpr ⟨hn,hq⟩,rfl⟩,by rw [natDegree_sub_eq_left_of_natDegree_lt hl,he]⟩,?_⟩
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt hb,sub_zero]

theorem fewer {b : R[X]} (h : ℕ) (hb : b ∈ s)
    (hm : ∀ p ∈ s, b.natDegree ≤ p.natDegree) :
    (level (reduced s b h) b.natDegree).card < (level s b.natDegree).card := by
  let j := b.natDegree
  let z := b.coeff j
  have hz : z ∈ level s j := mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,rfl⟩,rfl⟩
  have hs : level (reduced s b h) j ⊆ ((level s j).erase z).image (fun x => x-z) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    have hj : q.natDegree = j := by
      rcases (paired_min s hm h q hq).eq_or_lt with ht|ht
      · exact ht.symm
      rw [natDegree_sub_eq_left_of_natDegree_lt ht] at he
      exact he
    refine mem_image.mpr ⟨q.coeff j,mem_erase.mpr ⟨?_,?_⟩,(coeff_sub q b j).symm⟩
    · intro hqz
      have hn := leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hne)
      rw [← coeff_natDegree,he,coeff_sub,hqz] at hn
      exact hn (sub_self z)
    · rw [← paired_level s h j]
      exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,hj⟩,rfl⟩
  exact lt_of_le_of_lt ((card_le_card hs).trans card_image_le) (card_erase_lt_of_mem hz)

theorem descend (hs : proper s D) {b : R[X]} (h : ℕ) (hb : b ∈ s)
    (hm : ∀ p ∈ s, b.natDegree ≤ p.natDegree) :
    PET.WeightLT D (rank (reduced s b h) D) (rank s D) := by
  have hpos := (hs b hb).2.1
  have hd := (hs b hb).2.2
  let i : Fin D := ⟨D-b.natDegree,by omega⟩
  refine ⟨i,?_,?_⟩
  · intro k hk
    change k.val < D-b.natDegree at hk
    unfold rank
    rw [higher s h (show b.natDegree < D-k.val by omega)]
  unfold rank
  rw [show D-i.val = b.natDegree by dsimp [i];omega]
  exact fewer s h hb hm

end Progressions.PSZ.Mix

