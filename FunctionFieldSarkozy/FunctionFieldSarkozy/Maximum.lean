import FunctionFieldSarkozy.Weil
import FunctionFieldSarkozy.TheoremOne

/-!
The maximum D_q(N) of Theorem 1 and the nonzero constant shift in the
remark immediately after it. Multiplication by a nonzero scalar preserves
the degree box and irreducibility, so all these maxima agree.
-/
namespace FunctionFieldSarkozy
open Polynomial Finset Filter Real Paper
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {N : ℕ} {a b : K}

def AvoidsAt (a : K) (A : Finset K[X]) : Prop :=
  ∀ f ∈ A, ∀ g ∈ A, ¬Irreducible (f - g + C a)

def family (a : K) (N : ℕ) := (box K N).powerset.filter (AvoidsAt a)

def shiftedD (a : K) (N : ℕ) : ℕ := (family a N).sup Finset.card
def D (K : Type*) [Field K] [Fintype K] (N : ℕ) : ℕ := shiftedD (1:K) N

theorem mem_family {A : Finset K[X]} :
    A ∈ family a N ↔ Bounded N A ∧ AvoidsAt a A := by
  rw [family,mem_filter,mem_powerset]
  exact and_congr ⟨fun h f hf => mem_box.mp (h hf),fun h f hf => mem_box.mpr (h f hf)⟩ Iff.rfl

theorem mem_family_one {A : Finset K[X]} :
    A ∈ family (1:K) N ↔ Bounded N A ∧ Avoids A := by
  simp only [mem_family,AvoidsAt,map_one,Avoids]

theorem D_is_maximum (K : Type*) [Field K] [Fintype K] (N : ℕ) :
    (∃ A : Finset K[X], Bounded N A ∧ Avoids A ∧ D K N = A.card) ∧
    (∀ A : Finset K[X], Bounded N A → Avoids A → A.card ≤ D K N) := by
  have hn : (family (1:K) N).Nonempty :=
    ⟨∅,mem_family_one.mpr (by simp [Bounded,Avoids])⟩
  obtain ⟨A,hA,he⟩ := exists_mem_eq_sup _ hn Finset.card
  obtain ⟨hb,ha⟩ := mem_family_one.mp hA
  exact ⟨⟨A,hb,ha,he⟩,fun _ hb ha => le_sup (mem_family_one.mpr ⟨hb,ha⟩)⟩

theorem scale_le (ha : a ≠ 0) (hb : b ≠ 0) (N : ℕ) : shiftedD a N ≤ shiftedD b N := by
  let c := b/a
  have hc : c ≠ 0 := div_ne_zero hb ha
  have h : a*c = b := mul_div_cancel₀ b ha
  unfold shiftedD
  apply Finset.sup_le
  intro A hA
  obtain ⟨hd,hf⟩ := mem_family.mp hA
  let B := A.image (fun f => f*C c)
  have he : B.card = A.card := card_image_of_injective _ (fun _ _ h =>
    mul_right_cancel₀ (C_ne_zero.mpr hc) h)
  rw [← he]
  apply le_sup (s:=family b N) (f:=Finset.card)
  rw [mem_family]
  constructor
  · intro f hB
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hB
    rw [natDegree_mul_C hc]
    exact hd g hg
  intro f hB g hB' hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hB
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hB'
  apply hf x hx y hy
  apply (associated_mul_unit_left _ (C c) (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))).irreducible_iff.mp
  rw [add_mul,sub_mul,← map_mul,h]
  exact hi

theorem shiftedD_eq (ha : a ≠ 0) (N : ℕ) : shiftedD a N = D K N :=
  le_antisymm (scale_le ha one_ne_zero N) (scale_le one_ne_zero ha N)

theorem theorem_1_lower_D (K : Type*) [Field K] [Fintype K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      Real.exp ((gamma K * log 2 - ε) * N * log (Fintype.card K : ℝ) /
        ((Fintype.card K : ℝ) * log (N:ℝ))) ≤ (D K N:ℝ) := by
  filter_upwards [theorem_1_lower K ε hε] with N hN
  obtain ⟨A,hb,ha,hl⟩ := hN
  exact hl.trans (by exact_mod_cast (D_is_maximum K N).2 A hb ha)

theorem theorem_1_upper_D (h : ringChar K ≠ 2)
    (p : Hayes.Pollack K) (w : Hayes.Weil22 K) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (D K N:ℝ) ≤ C * (Fintype.card K : ℝ)^(((N:ℝ)+1)*(11/12+ε)) := by
  obtain ⟨M,hM,he⟩ := theorem_1_upper_of_pollack_and_weil h p w ε hε
  refine ⟨M,hM,?_⟩
  filter_upwards [he] with N hN
  obtain ⟨A,hb,ha,he⟩ := (D_is_maximum K N).1
  rw [he]
  exact hN A hb ha

end
end FunctionFieldSarkozy
