import OddPowers.VMVTScale
import OddPowers.VMVTMoves
import Mathlib.Data.Finset.Max

/-! Partition into residue classes, with a simultaneous decomposition
of the signal and its mass. -/

noncomputable section
open Finset
namespace OddPowers.VMVT.Broad

variable {Ω : Type} {t : ℕ → ℕ} {w : Ω → ℝ} {f : ℕ → Ω → ℂ}
    {S T A B : Finset ℕ} {μ : ℕ → ℝ} {p d l H a b n i j : ℕ} {E L : ℝ}

def cut (n : ℕ) (t : ℕ → ℕ) (S : Finset ℕ) (j : ℕ) :=
  S.filter (fun z => t z % n = j)

lemma sub (n t S j) : cut n t S j ⊆ S := filter_subset _ _

lemma ball (p a t S j) : Ball p a t (cut (p^a) t S j) :=
  ⟨j,fun _ hz => (mem_filter.mp hz).2⟩

lemma ball_one (p t S j) : Ball p 1 t (cut p t S j) := by
  simpa using ball p 1 t S j

lemma separate (t S) (hne : i ≠ j) :
    Apart p t (cut p t S i) (cut p t S j) := by
  intro x hx y hy
  rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2]
  exact hne

lemma mass_nn (h : ∀ z, 0 ≤ μ z) (S : Finset ℕ) : 0 ≤ mass μ S :=
  sum_nonneg (fun z _ => h z)

lemma mass_le (h : ∀ z, 0 ≤ μ z) (hsub : T ⊆ S) : mass μ T ≤ mass μ S :=
  sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => h z)

lemma sum_cut {M : Type} [AddCommMonoid M] (hn : 0 < n) (t : ℕ → ℕ) (S : Finset ℕ)
    (g : ℕ → M) : ∑ j ∈ range n, ∑ z ∈ cut n t S j, g z = ∑ z ∈ S, g z :=
  sum_fiberwise_of_maps_to (fun z _ => mem_range.mpr (Nat.mod_lt (t z) hn)) g

lemma mass_pow (hn : 0 < n) (t : ℕ → ℕ) (S : Finset ℕ)
    (h : ∀ z, 0 ≤ μ z) (ha : 1 ≤ a) :
    ∑ j ∈ range n, mass μ (cut n t S j)^a ≤ (mass μ S)^a := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  have e : ∑ j ∈ range n, mass μ (cut n t S j) = mass μ S := sum_cut hn t S μ
  rw [hk,pow_succ]
  conv => rhs; rhs; rw [← e]
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mass_nn h _) (mass_le h (sub _ _ _ _)) _)
    (mass_nn h _)

lemma signal_le (hn : 0 < n) (t : ℕ → ℕ) (S : Finset ℕ) (f : ℕ → Ω → ℂ) (x : Ω) :
    ‖signal f S x‖ ≤ ∑ j ∈ range n, ‖signal f (cut n t S j) x‖ := by
  have e : ∑ j ∈ range n, signal f (cut n t S j) x = signal f S x :=
    sum_cut hn t S (fun z => f z x)
  rw [← e]
  exact norm_sum_le _ _

lemma card_max {s : Finset ℕ} {g : ℕ → ℝ} {m : ℝ}
    (h : ∀ j ∈ s, g j ≤ m) : ∑ j ∈ s, g j ≤ (s.card:ℝ)*m := by
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

lemma signal_pow (hn : 0 < n) (t : ℕ → ℕ) (S : Finset ℕ) (f : ℕ → Ω → ℂ)
    (x : Ω) (k : ℕ) :
    ‖signal f S x‖^k ≤ (n:ℝ)^k * ∑ j ∈ range n, ‖signal f (cut n t S j) x‖^k := by
  obtain ⟨i,hi,hm⟩ := exists_max_image (range n) (fun j => ‖signal f (cut n t S j) x‖)
    ⟨0,mem_range.mpr hn⟩
  have he := (signal_le hn t S f x).trans (card_max hm)
  rw [card_range] at he
  have ht := pow_le_pow_left₀ (norm_nonneg _) he k
  rw [mul_pow] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (single_le_sum (fun j _ => pow_nonneg (norm_nonneg (signal f (cut n t S j) x)) k) hi) (by positivity))

lemma tri_pos (hd : 1 ≤ d) : 1 ≤ tri d := tri_mono hd

end OddPowers.VMVT.Broad
end
