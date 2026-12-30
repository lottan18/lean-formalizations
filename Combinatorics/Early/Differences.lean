import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.IntervalCases
open Finset
namespace Early.Differences
variable {N M : ℕ} {A : Finset ℕ}

def Free (X : ℕ → Prop) (A : Finset ℕ) :=
  ∀ a ∈ A, ∀ b ∈ A, b < a → ¬ X (a-b)

def Bound (X : ℕ → Prop) (N k : ℕ) :=
  ∀ A : Finset ℕ, A ⊆ range N → Free X A → A.card ≤ k

def Sharp (X : ℕ → Prop) (N k : ℕ) :=
  Bound X N k ∧ ∃ A : Finset ℕ, A ⊆ range N ∧ Free X A ∧ A.card = k

variable {X : ℕ → Prop} {l k : ℕ}

theorem Bound.mono (h : Bound X N k) (hm : M ≤ N) : Bound X M k :=
  fun A ha => h A (ha.trans (range_mono hm))

theorem Bound.add (h : Bound X N k) (h' : Bound X M l) : Bound X (N+M) (k+l) := by
  intro A ha hf
  let b := A.filter fun a => a < N
  let c := A.filter fun a => ¬a < N
  have hb : b.card ≤ k := h b (fun x hx => mem_range.mpr (mem_filter.mp hx).2)
    (fun x hx y hy => hf x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
  let f := fun a => a-N
  have hc : (c.image f).card ≤ l := by
    apply h'
    · intro x hx
      obtain ⟨a,h₁,rfl⟩ := mem_image.mp hx
      have ⟨hA,hN⟩ := mem_filter.mp h₁
      have := mem_range.mp (ha hA)
      apply mem_range.mpr
      unfold f
      omega
    intro x hx y hy hxy
    obtain ⟨a,h₁,rfl⟩ := mem_image.mp hx
    obtain ⟨b,h₂,rfl⟩ := mem_image.mp hy
    obtain ⟨ha',haN⟩ := mem_filter.mp h₁
    obtain ⟨hb',hbN⟩ := mem_filter.mp h₂
    unfold f at hxy ⊢
    rw [show a-N-(b-N)=a-b by omega]
    exact hf a ha' b hb' (by omega)
  have hinj : Set.InjOn f c := by
    intro x hx y hy h
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    unfold f at h
    omega
  rw [card_image_of_injOn hinj] at hc
  exact (card_filter_add_card_filter_not (s:=A) (fun a => a < N)).symm.le.trans
    (Nat.add_le_add hb hc)

/-- Branch on a vertex, deleting its neighbors if included. -/
def check (p : ℕ → Bool) : ℕ → List ℕ → ℕ → Bool
  | _, [], _ => true
  | 0, _::_, _ => false
  | _+1, _::_, 0 => false
  | n+1, x::xs, k+1 => check p n (xs.filter fun y => !p (y-x) && !p (x-y)) k &&
      check p n xs (k+1)


theorem certified (p : ℕ → Bool) (hp : ∀ n, p n = true → 0 < n ∧ X n)
    (fuel : ℕ) (xs : List ℕ) (h : check p fuel xs k = true)
    (ha : ∀ x ∈ A, x ∈ xs) (hf : Free X A) : A.card ≤ k := by
  induction fuel generalizing xs A k with
  | zero =>
    cases xs with
    | nil => simp [show A = ∅ from eq_empty_iff_forall_notMem.mpr
        (fun x hx => by simpa using ha x hx)]
    | cons => simp [check] at h
  | succ n ih =>
    cases xs with
    | nil => simp [show A = ∅ from eq_empty_iff_forall_notMem.mpr
        (fun x hx => by simpa using ha x hx)]
    | cons x xs =>
      cases k with
      | zero => simp [check] at h
      | succ k =>
        rw [check,Bool.and_eq_true] at h
        by_cases hx : x ∈ A
        · have hh : (A.erase x).card ≤ k := by
            apply ih _ h.1
            · intro y hy
              obtain ⟨hne,hy'⟩ := mem_erase.mp hy
              have h₁ : p (y-x) = false := by
                by_contra! e
                obtain ⟨h₁,h₂⟩ := hp _ (by simpa using e)
                exact hf y hy' x hx (by omega) h₂
              have h₂ : p (x-y) = false := by
                by_contra! e
                obtain ⟨h₁,h₂⟩ := hp _ (by simpa using e)
                exact hf x hx y hy' (by omega) h₂
              simp [h₁,h₂,(List.mem_cons.mp (ha y hy')).resolve_left hne]
            exact fun a ha b hb => hf a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
          rw [card_erase_of_mem hx] at hh
          omega
        · exact ih xs h.2 (fun y hy => (List.mem_cons.mp (ha y hy)).resolve_left
            (fun he => hx (he ▸ hy))) hf

theorem base (p : ℕ → Bool) (hp : ∀ n, p n = true → 0 < n ∧ X n)
    (h : check p N (List.range N) k = true) : Bound X N k :=
  fun _ ha => certified p hp _ _ h (fun _ hx => List.mem_range.mpr (mem_range.mp (ha hx)))

end Early.Differences
