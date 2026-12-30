import Early.Ramsey
import Early.Vandermonde
import Mathlib.Order.Interval.Finset.Nat
open Finset
namespace Early.Lattice
variable {r d k N : ℕ}

def edge (d x y : ℕ) (j : Fin d) : ℕ := y^(j.val+1) - x^(j.val+1)

def inside (N : ℕ) (v : Fin d → ℕ) := ∀ i, 0 < v i ∧ v i ≤ N

theorem valid {x y M : ℕ} (hx : 0 < x) (h : x < y) (hy : y ≤ M) (hn : M^d - 1 ≤ N) :
    inside N (edge d x y) := by
  intro j
  have hl := Nat.pow_lt_pow_left h (by omega : j.val+1 ≠ 0)
  have hu : y^(j.val+1) ≤ M^d :=
    (Nat.pow_le_pow_left hy _).trans (Nat.pow_le_pow_right (by omega) j.isLt)
  have hp : 0 < x^(j.val+1) := Nat.pow_pos hx
  unfold edge
  omega

theorem telescope {a : Fin (k+1) → ℕ} (ha : StrictMono a) :
    (∑ i : Fin k, edge d (a i.castSucc) (a i.succ)) =
      edge d (a 0) (a (Fin.last k)) := by
  funext j
  let f (i : Fin (k+1)) := a i ^ (j.val+1)
  have hf (i : Fin k) : f i.castSucc ≤ f i.succ :=
    Nat.pow_le_pow_left (ha (Fin.castSucc_lt_succ (i:=i))).le _

  rw [Finset.sum_apply]
  change ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0
  apply Nat.eq_sub_of_add_eq
  have he := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  have hh : (∑ i : Fin k, (f i.succ - f i.castSucc)) + (∑ i : Fin k, f i.castSucc) =
      ∑ i : Fin k, f i.succ := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hf i)
  omega

/-- Schur's theorem in integer lattices, Theorem 1.5. Here k counts
the summands and the paper uses k+1 for the length of the equation. -/
theorem theorem_1_5 (hd : 0 < d) (hk : d ≤ k)
    (hn : (Ramsey.number r (k+1) (by omega))^d - 1 ≤ N)
    (c : (Fin d → ℕ) → Fin r) :
    ∃ (v : Fin k → Fin d → ℕ) (w : Fin d → ℕ),
      (∀ i, inside N (v i)) ∧ inside N w ∧ (∑ i, v i) = w ∧
      (∀ i, c (v i) = c w) ∧
      LinearIndependent ℝ (fun i : Fin d => fun j : Fin d =>
        (v (i.castLE hk) j : ℝ)) := by
  let M := Ramsey.number r (k+1) (by omega)
  obtain ⟨col,S,hS,hcard,hc⟩ := Ramsey.spec (r:=r) (show 0 < k+1 by omega)
    (Icc 1 M) (by simp [Nat.card_Icc,M]) (fun x y => c (edge d x y))
  let a := S.orderEmbOfFin hcard
  have ha (i : Fin (k+1)) : 1 ≤ a i ∧ a i ≤ M :=
    mem_Icc.mp (hS (S.orderEmbOfFin_mem hcard i))
  have hv (i j) (h : i < j) : inside N (edge d (a i) (a j)) :=
    valid (ha i).1 (a.strictMono h) (ha j).2 hn
  have he (i j) (h : i < j) : c (edge d (a i) (a j)) = col :=
    hc _ (S.orderEmbOfFin_mem hcard i) _ (S.orderEmbOfFin_mem hcard j) (a.strictMono h)
  have hl : (0 : Fin (k+1)) < Fin.last k := by change 0 < k; omega
  refine ⟨fun i => edge d (a i.castSucc) (a i.succ),edge d (a 0) (a (Fin.last k)),
    fun i => hv _ _ (Fin.castSucc_lt_succ (i:=i)),hv _ _ hl,telescope a.strictMono,
    fun i => (he _ _ (Fin.castSucc_lt_succ (i:=i))).trans (he _ _ hl).symm,?_⟩
  let x (i : Fin (d+1)) : ℝ := a (i.castLE (Nat.succ_le_succ hk))
  have hx : Function.Injective x := by
    intro i j hij
    have hh := a.injective (Nat.cast_injective (R:=ℝ) hij)
    exact Fin.ext (congrArg (@Fin.val (k+1)) hh)
  convert independent hx using 1
  funext i j
  unfold edge
  rw [Nat.cast_sub (Nat.pow_le_pow_left (a.strictMono
    (Fin.castSucc_lt_succ (i:=i.castLE hk))).le _),Nat.cast_pow,Nat.cast_pow]
  rfl

end Early.Lattice
