import OddPowers.ModernShift
import Mathlib.Algebra.BigOperators.Intervals

/-! Group the shifted sums by the first d moments. Moment zero
is fixed by the tuple length and is included in the lower box. -/

noncomputable section
open Finset Real CircleMethod
namespace OddPowers.Modern
open VMVT
variable {P q d k s : ℕ} {a : ℤ} {α : ℝ}

abbrev Profile (d : ℕ) := (Fin d → ℕ) × ℕ

def profile (d : ℕ) (x : Fin s → ℕ) : Profile d :=
  (fun j => moment x j, moment x d)

def length (s P j : ℕ) : ℕ := s * (2*P)^j

def box (s P d : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun j : Fin d => Icc 1 (length s P j))

def profiles (s P d : ℕ) : Finset (Profile d) :=
  box s P d ×ˢ Icc 1 (length s P d)

theorem box_size (hs : 2*s=d*(d+1)) :
    (box s P d).card * length s P d = s^(d+1) * (2*P)^s := by
  have he : (∑ j ∈ range (d+1), j) = s := by
    have h := sum_range_id_mul_two (d+1)
    rw [Nat.add_sub_cancel,mul_comm (d+1),← hs] at h
    omega
  have hh : (box s P d).card = ∏ j ∈ range d, length s P j := by
    unfold box
    rw [Fintype.card_piFinset,← Fin.prod_univ_eq_prod_range]
    simp [Nat.card_Icc]
  rw [hh,← prod_range_succ]
  unfold length
  rw [prod_mul_distrib,prod_const,card_range,prod_pow_eq_pow_sum,he]

theorem profile_mem (hs : 1 ≤ s) (d : ℕ) {x : Fin s → ℕ} (hx : x ∈ tuples s (2*P)) :
    profile d x ∈ profiles s P d := by
  have h (j : ℕ) : moment x j ∈ Icc 1 (length s P j) := by
    have h1 : (∑ _ : Fin s, 1) ≤ moment x j :=
      sum_le_sum fun i _ => Nat.one_le_pow _ _ ((tuple_mem x).mp hx i).1
    have h2 : moment x j ≤ ∑ _ : Fin s, (2*P)^j :=
      sum_le_sum fun i _ => Nat.pow_le_pow_left ((tuple_mem x).mp hx i).2 _
    simp at h1 h2
    exact mem_Icc.mpr ⟨hs.trans h1,h2⟩
  exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => h _,h _⟩

theorem profile_eq {x y : Fin s → ℕ} (d : ℕ) :
    profile d x = profile d y ↔ ∀ j ∈ Icc 1 d, moment x j = moment y j := by
  constructor
  · intro h j hj
    obtain ⟨_,hj⟩ := mem_Icc.mp hj
    rcases hj.eq_or_lt with rfl|hlt
    · exact congrArg Prod.snd h
    exact congrFun (congrArg Prod.fst h) ⟨j,hlt⟩
  intro h
  have hm (j : ℕ) (hj : j ≤ d) : moment x j = moment y j := by
    by_cases hz : j = 0
    · simp [moment,hz]
    exact h j (mem_Icc.mpr ⟨by omega,hj⟩)
  exact Prod.ext (funext fun i => hm _ i.isLt.le) (hm _ le_rfl)

def freq (d s P : ℕ) (u : Profile d) :=
  (tuples s (2*P)).filter fun x => profile d x = u

theorem counts (hs : 1 ≤ s) :
    (∑ u ∈ profiles s P d, ((freq d s P u).card:ℝ)^2) = VMVT.count d s (2*P) := by
  classical
  let T := tuples s (2*P)
  let V := (T ×ˢ T).filter (fun p : (Fin s → ℕ) × (Fin s → ℕ) => ∀ j ∈ Icc 1 d, moment p.1 j = moment p.2 j)
  have hm : Set.MapsTo (fun p : (Fin s → ℕ) × (Fin s → ℕ) => profile d p.1) ↑V ↑(profiles s P d) :=
    fun _ hp => by
      simp only [mem_coe,V,mem_filter,mem_product] at hp
      exact profile_mem hs d hp.1.1
  have he₀ : VMVT.count d s (2*P) = V.card := by
    unfold VMVT.count V T
    congr 2
  rw [he₀]
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  apply sum_congr rfl
  intro u _
  have he : V.filter (fun p : (Fin s → ℕ) × (Fin s → ℕ) => profile d p.1 = u) = freq d s P u ×ˢ freq d s P u := by
    ext p
    simp only [V,T,freq,mem_filter,mem_product,← profile_eq]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,he⟩,hu⟩
      exact ⟨⟨ha,hu⟩,hb,he.symm.trans hu⟩
    rintro ⟨⟨ha,hu⟩,hb,hv⟩
    exact ⟨⟨⟨ha,hb⟩,hu.trans hv.symm⟩,hu⟩
  rw [he,card_product,Nat.cast_mul,sq]

end OddPowers.Modern
end
