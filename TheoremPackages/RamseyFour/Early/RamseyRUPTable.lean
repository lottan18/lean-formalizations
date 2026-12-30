import Early.RamseyRUP

/-! Balanced tables for kernel checks of finite propagation steps.
Each certificate refers to the table by index. The prefix is checked
against the original graph clauses before the learned clauses are used. -/
namespace Early.Ramsey.RUP

inductive Table where
  | leaf : ℕ → Table
  | node : Table → Table → Table

def Table.get : Table → ℕ → ℕ
  | .leaf a, _ => a
  | .node l r, i => if i%2 = 0 then l.get (i/2) else r.get (i/2)

def prefixOK (db : ℕ → ℕ) (k : ℕ) : List ℕ → Bool
  | [] => true
  | c :: cs => decide (db k = c) && prefixOK db (k+1) cs

theorem initial {P : ℕ → Prop} {db : ℕ → ℕ} {cs : List ℕ}
    (h : ∀ c ∈ cs, Holds P c) (ok : prefixOK db 0 cs = true) :
    Before P db cs.length := by
  suffices ∀ k : ℕ, Before P db k → prefixOK db k cs = true →
      Before P db (k+cs.length) by
    simpa using this 0 (by intro i hi; omega) ok
  clear ok
  induction cs with
  | nil => exact fun _ old _ => old
  | cons c cs ih =>
    intro k old ok
    simp only [prefixOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    have step : Before P db (k+1) := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · exact old _ hi
      rw [ok.1]
      exact h _ (List.mem_cons_self ..)
    rw [List.length_cons,show k+(cs.length+1) = k+1+cs.length by omega]
    exact ih (fun _ hc => h _ (List.mem_cons_of_mem _ hc)) _ step ok.2

end Early.Ramsey.RUP
