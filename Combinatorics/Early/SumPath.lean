import Early.SumProductBase
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The 285 paths of §2.1

Each vertex records two normalized indices. Its coordinates in the
diagram are their sum and product. A strict increase in the product
order yields a strict increase after evaluation at any x,d > 0. -/
open Finset
open scoped Pointwise
namespace Early.SumProduct.Paths

abbrev Pair := ℕ × ℕ
def point (p : Pair) := (p.1+p.2,p.1*p.2)
def eval (x d : ℕ) (p : Pair) := (x+p.1*d) * (x+p.2*d)
abbrev Good (k : ℕ) (s : List ℕ) (p : List Pair) :=
  p.length = 3*k-3 ∧ (∀ a ∈ p, a.1 ∈ s ∧ a.2 ∈ s) ∧
    p.Pairwise (fun a b => point a < point b)

instance (k : ℕ) (s : List ℕ) (p : List Pair) : Decidable (Good k s p) := by
  unfold Good
  have h : Decidable (∀ a ∈ p, a.1 ∈ s ∧ a.2 ∈ s) := by infer_instance
  letI dr : DecidableRel (fun a b : Pair => point a < point b) := fun a b =>
    decidable_of_iff ((point a).1 ≤ (point b).1 ∧ (point a).2 ≤ (point b).2 ∧
      ¬ ((point b).1 ≤ (point a).1 ∧ (point b).2 ≤ (point a).2))
        (by dsimp only; rw [lt_iff_le_not_ge]; exact and_assoc.symm)
  have hp : Decidable (p.Pairwise (fun a b => point a < point b)) := by infer_instance
  infer_instance

def run (k : ℕ) : List (List ℕ) → List (List Pair) → Bool
  | [],[] => true
  | s::ss,p::ps => decide (Good k (0::s) p) && run k ss ps
  | _,_ => false

def domain (k : ℕ) := (List.range (2*k-4)).map Nat.succ
def casesFor (k : ℕ) := (domain k).sublistsLen (k-1)

theorem run_sound {k : ℕ} {ss : List (List ℕ)} {ps : List (List Pair)}
    (h : run k ss ps = true) {s : List ℕ} (hs : s ∈ ss) : ∃ p, Good k (0::s) p := by
  induction ss generalizing ps with
  | nil => simp at hs
  | cons t ts ih =>
    cases ps with
    | nil => simp [run] at h
    | cons p ps =>
      simp only [run,Bool.and_eq_true,decide_eq_true_eq] at h
      rcases List.mem_cons.mp hs with rfl|hs
      · exact ⟨p,h.1⟩
      exact ih h.2 hs

theorem formula (x d : ℕ) (p : Pair) :
    eval x d p = x*x + (point p).1 * d * x + (point p).2 * d^2 := by
  unfold eval point
  dsimp
  ring

theorem increases {x d : ℕ} (hx : 0 < x) (hd : 0 < d)
    {p q : Pair} (h : point p < point q) : eval x d p < eval x d q := by
  rw [formula,formula]
  have hu := h.le.1
  have hv := h.le.2
  have h₁ := Nat.mul_le_mul_right x (Nat.mul_le_mul_right d hu)
  have h₂ := Nat.mul_le_mul_right (d^2) hv
  rcases lt_or_eq_of_le hu with h'|h'
  · have ht := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h' hd) hx
    omega
  have ht : (point p).2 < (point q).2 := lt_of_le_of_ne hv (fun ht => h.ne (Prod.ext h' ht))
  have := Nat.mul_lt_mul_of_pos_right ht (pow_pos hd 2)
  omega

theorem at_least {k x d : ℕ} {s : List ℕ} {A : Finset ℕ} {p : List Pair}
    (hx : 0 < x) (hd : 0 < d) (h : Good k s p)
    (hc : ∀ a ∈ s, x+a*d ∈ A) : 3*k-3 ≤ (A*A).card := by
  have hm : (p.map (eval x d)).Pairwise (· < ·) :=
    List.pairwise_map.mpr (h.2.2.imp fun hab => increases hx hd hab)
  have hn := hm.imp (fun h => ne_of_lt h)
  have ht : (p.map (eval x d)).toFinset ⊆ A*A := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨h₁,h₂⟩ := h.2.1 a ha
    exact mem_mul.mpr ⟨_,hc _ h₁,_,hc _ h₂,rfl⟩
  simpa only [List.toFinset_card_of_nodup (show (p.map (eval x d)).Nodup from hn),
    List.length_map,h.1] using card_le_card ht

theorem casesFor_complete {k : ℕ} {S : Finset ℕ} (hc : S.card = k)
    (hz : 0 ∈ S) (hb : ∀ i ∈ S, i ≤ 2*k-4) :
    ∃ s ∈ casesFor k, (0::s).toFinset = S := by
  let s := (domain k).filter fun i => i ∈ S
  have he : s.toFinset = S.erase 0 := by
    ext j
    rw [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_erase]
    constructor
    · rintro ⟨hj,hS⟩
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hj
      exact ⟨Nat.succ_ne_zero _,hS⟩
    · rintro ⟨hj,hS⟩
      have := hb j hS
      exact ⟨List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),by omega⟩,hS⟩
  have hn : s.Nodup := ((List.nodup_range).map Nat.succ_injective).filter _
  have hl : s.length = k-1 := by rw [← List.toFinset_card_of_nodup hn,he,card_erase_of_mem hz,hc]
  refine ⟨s,?_,by rw [List.toFinset_cons,he,insert_erase hz]⟩
  rw [casesFor,← hl]
  exact List.mem_sublistsLen_self (List.filter_sublist)

end Early.SumProduct.Paths
