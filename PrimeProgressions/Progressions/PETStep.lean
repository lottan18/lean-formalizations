import Progressions.PETAverage

/-!
# One weighted PET step

Recenter all factors at the pivot. The constant factors enter
Cauchy--Schwarz just once and become majorants. The remaining factors
are doubled, including every moving majorant from an earlier step.
-/
noncomputable section
open Finset Polynomial PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
open scoped Classical
namespace Progressions.PET
open GCS

variable {ι : Type} {d n N H M : ℕ} {s t : Finset ι} {p : ι → Y d}

def fixedSet (t : Finset ι) (q : ι → Polynomial R) :=
  t.filter fun j => ¬ 0 < (q j).natDegree

def movingSet (t : Finset ι) (q : ι → Polynomial R) :=
  t.filter fun j => 0 < (q j).natDegree

theorem prod_keep (q : ι → Polynomial R) (F : ι × Bool → ℝ) :
    (∏ x ∈ keep t q, F x) =
      (∏ j ∈ fixedSet t q, F (j,false)) *
      ((∏ j ∈ movingSet t q, F (j,false)) * ∏ j ∈ movingSet t q, F (j,true)) := by
  simp only [keep,fixedSet,movingSet,prod_filter,prod_product,Fintype.prod_bool,
    ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : 0 < (q j).natDegree <;> simp [h,mul_comm]

abbrev Point (n H d N : ℕ) := Params n H × Box d N

def fixedPart (t : Finset ι) (p : ι → Y d) (i : Fin d) (a : ι)
    (F : ι → Box d N → ℝ) (z : Point n H d N) :=
  ∏ j ∈ fixedSet t (projected p i a), F j (z.2 + pos N (p j - p a) z.1 0)

def movingPart (t : Finset ι) (p : ι → Y d) (i : Fin d) (a : ι)
    (F : ι → Box d N → ℝ) (z : Point n H d N) (y : ℤ) :=
  ∏ j ∈ movingSet t (projected p i a), F j (z.2 + pos N (p j - p a) z.1 y)

theorem fixed_le {ρ : Box d N → ℝ} {f : ι → Box d N → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (hf : ∀ j ∈ s, ∀ x, |f j x| ≤ ρ x)
    (i : Fin d) (a : ι) (z : Point n H d N) :
    |fixedPart t p i a (factor s ρ f) z| ≤ fixedPart t p i a (fun _ => ρ) z := by
  rw [fixedPart,fixedPart,abs_prod]
  exact prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => factor_le hρ hf j _

theorem pivot_prod (hp : System n p) (i : Fin d) (a : ι)
    (F : ι → Box d N → ℝ) (u : Params n H) (y : ℤ) (x : Box d N) :
    (∏ j ∈ t, F j (x + pos N (p j - p a) u y)) =
      fixedPart t p i a F (u,x) * movingPart t p i a F (u,x) y := by
  rw [← prod_filter_mul_prod_filter_not t
    (fun j => 0 < (projected p i a j).natDegree),mul_comm]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [pos_const hp i (mem_filter.mp hj).2]

variable [NeZero N]

theorem row_pivot (hp : System n p) (i : Fin d) (a : ι) (ρ : Box d N → ℝ)
    (f : ι → Box d N → ℝ) :
    row n H s t p ρ f =
      value (fixedPart (n:=n) (H:=H) t p i a (factor s ρ f))
        (movingPart t p i a (factor s ρ f)) := by
  funext y
  rw [row,value,av_prod]
  congr 1
  funext u
  rw [← average_equiv (Equiv.addRight (-pos N (p a) u y))]
  congr 1
  funext x
  rw [← pivot_prod hp i a]
  refine prod_congr rfl fun j _ => ?_
  rw [Equiv.coe_addRight,pos_sub]
  rw [sub_eq_add_neg,add_assoc,add_comm (-pos N (p a) u y)]

def stationaryMass (n H : ℕ) (t : Finset ι) (p : ι → Y d) (i : Fin d) (a : ι)
    (ρ : Box d N → ℝ) :=
  average (fixedPart (n:=n) (H:=H) t p i a (fun _ => ρ))


omit [NeZero N] in
theorem factor_live (q : ι → Polynomial R) (ρ : Box d N → ℝ)
    (f : ι → Box d N → ℝ) (j : ι) (b : Bool) (hm : 0 < (q j).natDegree) :
    factor (live s q) ρ (f ∘ Prod.fst) (j,b) = factor s ρ f j := by
  have he : (j,b) ∈ live s q ↔ j ∈ s := by
    rw [live,mem_product,mem_filter]
    simp [hm]
  by_cases h : j ∈ s
  · rw [factor,if_pos (he.mpr h),factor,if_pos h]; rfl
  rw [factor,if_neg (mt he.mp h),factor,if_neg h]

omit [NeZero N] in
theorem prod_double (hp : System n p) (hs : Scoped n p) (i : Fin d) (a : ι)
    (ρ : Box d N → ℝ) (f : ι → Box d N → ℝ)
    (u : Params n H) (h h' : Fin H) (x : Box d N) (y : ℤ) :
    (∏ j ∈ keep t (projected p i a),
      factor (live s (projected p i a)) ρ (f ∘ Prod.fst) j
        (x + pos N (double n p a id j) (push (push u h) h') y)) =
    fixedPart t p i a (fun _ => ρ) (u,x) *
      (movingPart t p i a (factor s ρ f) (u,x) (y+(h.val+1:ℕ)) *
       movingPart t p i a (factor s ρ f) (u,x) (y+(h'.val+1:ℕ))) := by
  rw [prod_keep]
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    have hstat : ¬ 0 < (projected p i a j).natDegree := (mem_filter.mp hj).2
    rw [pos_double hs,pos_const hp i hstat]
    simp [factor,live,hstat]
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    have hm : 0 < (projected p i a j).natDegree := (mem_filter.mp hj).2
    rw [pos_double hs]
    rw [factor_live _ _ _ _ _ hm]
    rfl
  · refine prod_congr rfl fun j hj => ?_
    have hm : 0 < (projected p i a j).natDegree := (mem_filter.mp hj).2
    rw [pos_double hs]
    rw [factor_live _ _ _ _ _ hm]
    rfl

theorem row_double (hp : System n p) (hs : Scoped n p) (i : Fin d) (a : ι)
    (ρ : Box d N → ℝ) (f : ι → Box d N → ℝ) :
    row (n+2) H (live s (projected p i a)) (keep t (projected p i a))
      (double n p a id) ρ (f ∘ Prod.fst) =
    doubled H (fixedPart (n:=n) (H:=H) t p i a (fun _ => ρ))
      (movingPart t p i a (factor s ρ f)) := by
  funext y
  rw [row,average_push,average_push,doubled,av_prod]
  congr 1
  funext u
  simp_rw [prod_double hp hs i]
  simp_rw [← average_const_mul]
  conv => rhs; rw [average_comm]
  congr 1
  funext h
  rw [average_comm]

theorem step [NeZero H] [NeZero M] (hp : System n p) (hs : Scoped n p)
    (i : Fin d) (a : ι) {ρ : Box d N → ℝ} {f : ι → Box d N → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (hf : ∀ j ∈ s, ∀ x, |f j x| ≤ ρ x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, |row n H s t p ρ f y| ≤ C) :
    (max (|Terminal.window M (row n H s t p ρ f)| - 2*H*C/M) 0)^2 ≤
      stationaryMass n H t p i a ρ *
        Terminal.window M (row (n+2) H (live s (projected p i a))
          (keep t (projected p i a)) (double n p a id) ρ (f ∘ Prod.fst)) := by
  rw [row_double hp hs i a,row_pivot hp i a]
  simp_rw [row_pivot hp i a] at hb
  exact van_der_corput _ _ _ (fixed_le hρ hf i a) hC hb


theorem stationary_nonneg (i : Fin d) (a : ι) {ρ : Box d N → ℝ} (hρ : ∀ x, 0 ≤ ρ x) :
    0 ≤ stationaryMass n H t p i a ρ :=
  average_nonneg _ (fun _ => prod_nonneg (fun _ _ => hρ _))

omit [NeZero N] in
theorem factor_step {ρ : Box d N → ℝ} {f : ι → Box d N → ℝ}
    (hf : ∀ j ∈ s, ∀ x, |f j x| ≤ ρ x) (q : ι → Polynomial R) :
    ∀ j ∈ live s q, ∀ x, |(f ∘ Prod.fst) j x| ≤ ρ x :=
  fun _ hj => hf _ (mem_filter.mp (mem_product.mp hj).1).1

theorem step_upper [NeZero H] [NeZero M] (hp : System n p) (hs : Scoped n p)
    (i : Fin d) (a : ι) {ρ : Box d N → ℝ} {f : ι → Box d N → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (hf : ∀ j ∈ s, ∀ x, |f j x| ≤ ρ x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, |row n H s t p ρ f y| ≤ C) :
    |Terminal.window M (row n H s t p ρ f)| ≤
      2*H*C/M + Real.sqrt (stationaryMass n H t p i a ρ *
        |Terminal.window M (row (n+2) H (live s (projected p i a))
          (keep t (projected p i a)) (double n p a id) ρ (f ∘ Prod.fst))|) := by
  have h := step (H:=H) (M:=M) hp hs i a hρ hf hC hb
  rw [add_comm,← sub_le_iff_le_add]
  exact (le_max_left _ _).trans (Real.le_sqrt_of_sq_le (h.trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (stationary_nonneg i a hρ))))

end Progressions.PET

