import Progressions.PSZCompact
import Progressions.Recurrence

/-!
# Concrete polynomial orbits and lower bounds on return averages

The compact displacement argument applies to any orbit in a pseudometric
space with translation-invariant distances and a totally bounded range.
A second lemma turns the uniform return time into a quantitative lower
bound over all sufficiently long initial intervals.
-/

noncomputable section
open Finset PrimeLattice Polynomial
namespace Progressions.PSZ

namespace BasedPoly

private lemma diff_deg {R : Type*} [CommRing R] (p : R[X]) (a : R)
    {D : ℕ} (h : p.natDegree ≤ D+1) :
    (taylor a p - p - C (p.eval a)).natDegree ≤ D := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_sub]
  by_cases hi' : i = p.natDegree
  · rw [hi',coeff_taylor_natDegree,coeff_natDegree,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (show (taylor a p).natDegree < i by
    rw [natDegree_taylor]; omega),coeff_eq_zero_of_natDegree_lt (by omega),sub_self]

/-- Evaluation at positive integers of a zero-constant polynomial over
any commutative ring is a polynomial sequence in its additive group. -/
theorem of_polynomial {R : Type*} [CommRing R] (p : R[X])
    {D : ℕ} (h : p.natDegree ≤ D) (hz : p.eval 0 = 0) :
    BasedPoly D (fun n => p.eval (n:R)) := by
  induction D generalizing p with
  | zero =>
    have he : p = 0 := by
      calc
        p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
        _ = 0 := by rw [coeff_zero_eq_eval_zero,hz,map_zero]
    rw [BasedPoly]
    simp [he]
  | succ D ih =>
    rw [BasedPoly]
    refine ⟨by simpa using hz,fun a => ?_⟩
    let q := taylor (a:R) p - p - C (p.eval (a:R))
    have hh := ih q (diff_deg p _ h) (by simp [q,taylor_eval,hz])
    convert hh using 1
    funext n
    simp only [q,Nat.cast_add,eval_sub,taylor_eval,eval_C,add_comm (a:R) (n:R)]
    abel

theorem pi {ι G : Type*} [AddCommGroup G] {D : ℕ} {P : ℕ → ι → G}
    (h : ∀ i, BasedPoly D (fun n => P n i)) : BasedPoly D P := by
  induction D generalizing P with
  | zero =>
    rw [BasedPoly]
    exact fun n => funext fun i => (show ∀ n, P n i = 0 from h i) n
  | succ D ih =>
    rw [BasedPoly]
    exact ⟨funext (fun i => (h i).zero),fun a => ih (fun i => (h i).shift a)⟩

theorem grid {d D : ℕ} (c : GridIndex d D) :
    BasedPoly D (fun n i l => c i l * (n:ℤ)^(l.val+1)) := by
  apply pi
  intro i
  apply pi
  intro l
  let p := C (c i l) * X^(l.val+1)
  have hd : p.natDegree ≤ D :=
    (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact l.isLt)
  simpa only [p,eval_C_mul,eval_X_pow] using
    of_polynomial p hd (by simp [p,pow_succ])

end BasedPoly

namespace CompactDisplacement

variable {G : Type*} [AddCommGroup G]

/-- A finite net gives the required colouring of a compact orbit. -/
theorem of_orbit {X : Type*} [PseudoMetricSpace X] (F : G → X)
    (hpre : TotallyBounded (Set.range F))
    (htrans : ∀ x y : G, dist (F (x - y)) (F 0) = dist (F x) (F y)) :
    CompactDisplacement (fun g => dist (F g) (F 0)) := by
  classical
  refine ⟨dist_self _, fun x y => ?_, fun ε hε => ?_⟩
  · rw [htrans]; exact dist_triangle_right _ _ _
  obtain ⟨s,hs,hcov⟩ := Metric.totallyBounded_iff.mp hpre (ε/2) (by positivity)
  let _ := hs.fintype
  have hgood (g : G) : ∃ i : s, dist (F g) i.val < ε/2 := by
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hcov (Set.mem_range_self g))
    obtain ⟨hx',hball⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨x,hx'⟩,Metric.mem_ball.mp hball⟩
  choose f hf using hgood
  refine ⟨Fintype.card s,fun g => Fintype.equivFin s (f g),fun x y h => ?_⟩
  have hxy : f x = f y := (Fintype.equivFin s).injective h
  have hy := hf y
  rw [←hxy] at hy
  rw [htrans]
  exact (dist_triangle_right _ _ (f x).val).trans_lt (by linarith [hf x])

/-- Isometric actions with totally bounded orbits are the main example. -/
theorem of_isometry {X : Type*} [PseudoMetricSpace X] (T : G → X → X) (x : X)
    (hid : ∀ a, T 0 a = a) (hadd : ∀ g h a, T (g+h) a = T g (T h a))
    (hiso : ∀ g, Isometry (T g)) (hpre : TotallyBounded (Set.range (fun g => T g x))) :
    CompactDisplacement (fun g => dist (T g x) x) := by
  have hs (a b : G) : dist (T (a-b) x) (T 0 x) = dist (T a x) (T b x) := by
    rw [← (hiso b).dist_eq,←hadd,←hadd,add_sub_cancel,add_zero]
  simpa only [hid] using of_orbit (fun g => T g x) hpre hs

variable {δ : G → ℝ} (hδ : CompactDisplacement δ)
include hδ

theorem dilations {ι : Type} [Fintype ι] {D : ℕ} (P : ι → ℕ → G)
    (hp : ∀ i, BasedPoly D (P i)) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℕ, 0 < T ∧ ∀ r : ℕ, ∃ n : ℕ, 0 < n ∧ n ≤ T ∧
      ∀ i, δ (P i (r*n)) < ε := by
  obtain ⟨T,h⟩ := hδ.uniform D ι he
  obtain ⟨n,hn,ht,_⟩ := h P hp
  exact ⟨T,hn.trans_le ht,fun r => h (fun i n => P i (r*n)) (fun i => (hp i).dilate r)⟩

/-- Every nonnegative statistic bounded below near the identity has a
positive lower Cesàro bound. -/
theorem positive_mean {ι : Type} [Fintype ι] {D : ℕ} (P : ι → ℕ → G)
    (hp : ∀ i, BasedPoly D (P i)) {ε b : ℝ} (he : 0 < ε) (hb : 0 < b)
    (f : ℕ → ℝ) (hn : ∀ n, 0 ≤ f n)
    (hr : ∀ n, (∀ i, δ (P i n) < ε) → b ≤ f n) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ M, T ≤ M →
      c ≤ (∑ y ∈ Icc 1 M, f y) / M := by
  obtain ⟨T,hT,h⟩ := hδ.dilations P hp he
  let _ : NeZero T := ⟨hT.ne'⟩
  let t : Fin T → ℕ := fun i => i.val+1
  have ht (i) : 0 < t i := Nat.succ_pos _
  have hu (i) : t i ≤ T := i.isLt
  have hc : 0 < (Fintype.card (Fin T):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨b / (2*T*Fintype.card (Fin T)),by positivity,T,fun M hM =>
    count_dilations t ht hT hu hM hb f hn (fun r => ?_)⟩
  obtain ⟨n,hn',hnt,he'⟩ := h r
  let i : Fin T := ⟨n-1,by omega⟩
  have hi : t i = n := Nat.sub_add_cancel hn'
  have hs := single_le_sum (f:=fun j => f (r*t j)) (fun j _ => hn _) (mem_univ i)
  rw [hi] at hs
  exact (hr _ he').trans hs

end CompactDisplacement
end Progressions.PSZ

