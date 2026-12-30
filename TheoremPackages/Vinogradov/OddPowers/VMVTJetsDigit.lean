import OddPowers.VMVTJetsField
import Mathlib.Tactic.Ring

/-! Lifting the Taylor data from p to p^N by successive corrections
to the coefficients of the original linear combination. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace OddPowers.VMVT
namespace Jets

variable {p k l m : ℕ} {u v : ℤ} {F : ℕ → Polynomial ℤ}

def combination (k : ℕ) (F : ℕ → Polynomial ℤ) (r : ℕ → ℤ) :=
  ∑ i ∈ Icc 1 k, C (r i) * F i

def Matches (D u : ℤ) (l : ℕ) (P : Polynomial ℤ) (U : ℕ → ℤ) :=
  ∀ i ∈ Icc 1 l, D ∣ U i - (taylor u P).coeff i

def representatives (r : Vector p k) (i : ℕ) : ℤ :=
  if h : i ∈ Icc 1 k then (r ⟨i,h⟩).val else 0

lemma mapped [Fact p.Prime] (hF : Standard p k F) (r : Vector p k) :
    Polynomial.map (Int.castRingHom (ZMod p)) (combination k F (representatives r)) =
      form r := by
  rw [combination,Polynomial.map_sum,←sum_attach,attach_eq_univ,form]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.map_mul,Polynomial.map_C,hF i i.property,representatives,dif_pos i.property]
  change C (((r i).val:ℤ):ZMod p) * X^i.val = _
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

lemma matches_digit [Fact p.Prime] (hF : Standard p k F) (r : Vector p k)
    (U : ℕ → ℤ)
    (hh : ∀ i : ↥(Icc 1 l), (taylor (u:ZMod p) (form r)).coeff i.val = (U i.val:ZMod p)) :
    Matches p u l (combination k F (representatives r)) U := by
  intro i hi
  apply Int.modEq_iff_dvd.mp
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  change (Int.castRingHom (ZMod p)) _ = _
  rw [←coeff_map,map_taylor,mapped hF]
  exact hh ⟨i,hi⟩

lemma solve_digit [Fact p.Prime] (hkp : k<p) (hk : k=l+m) (hl : 1≤l)
    (hF : Standard p k F) (huv : m=0 ∨ (u:ZMod p)≠(v:ZMod p)) (U V : ℕ → ℤ) :
    ∃ r : ℕ → ℤ, Matches p u l (combination k F r) U ∧
      Matches p v m (combination k F r) V := by
  obtain ⟨r,hr⟩ := sample_surjective _ _ hkp hk hl huv
    (fun i => (U i.val:ZMod p),fun i => (V i.val:ZMod p))
  exact ⟨_,matches_digit hF r U (fun i => congrFun (congrArg Prod.fst hr) i),
    matches_digit hF r V (fun i => congrFun (congrArg Prod.snd hr) i)⟩

lemma combination_add (F : ℕ → Polynomial ℤ) (k : ℕ) (r s : ℕ → ℤ) (d : ℤ) :
    combination k F (fun i => r i + d*s i) = combination k F r + C d * combination k F s := by
  unfold combination
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_add,map_mul,add_mul,mul_assoc]

lemma combination_scale (F : ℕ → Polynomial ℤ) (k : ℕ) (r : ℕ → ℤ) (d : ℤ) :
    combination k F (fun i => d*r i) = C d * combination k F r := by
  unfold combination
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,mul_assoc]

def residual (p : ℕ) (u : ℤ) (P : Polynomial ℤ) (U : ℕ → ℤ) (i : ℕ) :=
  (U i - (taylor u P).coeff i)/(p:ℤ)

lemma Matches.step {D : ℤ} {P Q : Polynomial ℤ} {U : ℕ → ℤ}
    (h : Matches p u l P U) (hq : Matches D u l Q (residual p u P U)) :
    Matches (D*p) u l (P+C (p:ℤ)*Q) U := by
  intro i hi
  obtain ⟨t,ht⟩ := hq i hi
  have he := Int.mul_ediv_cancel' (h i hi)
  unfold residual at ht
  refine ⟨t,?_⟩
  rw [map_add,taylor_mul,taylor_C,coeff_add,coeff_C_mul]
  rw [sub_add_eq_sub_sub,←he]
  rw [show (U i - (taylor u P).coeff i)/(p:ℤ) = D*t + (taylor u Q).coeff i by
    exact sub_eq_iff_eq_add.mp ht]
  ring

lemma solve [Fact p.Prime] (hkp : k<p) (hk : k=l+m) (hl : 1≤l)
    (hF : Standard p k F) (huv : m=0 ∨ (u:ZMod p)≠(v:ZMod p))
    (N : ℕ) (U V : ℕ → ℤ) :
    ∃ r : ℕ → ℤ, Matches ((p:ℤ)^N) u l (combination k F r) U ∧
      Matches ((p:ℤ)^N) v m (combination k F r) V := by
  induction N generalizing U V with
  | zero => exact ⟨fun _ => 0,by simp [Matches]⟩
  | succ N ih =>
    obtain ⟨r,hu,hv⟩ := solve_digit hkp hk hl hF huv U V
    obtain ⟨s,hu',hv'⟩ := ih (residual p u (combination k F r) U)
      (residual p v (combination k F r) V)
    refine ⟨fun i => r i + p*s i,?_⟩
    rw [pow_succ,combination_add]
    exact ⟨hu.step hu',hv.step hv'⟩

end Jets

end OddPowers.VMVT
end
