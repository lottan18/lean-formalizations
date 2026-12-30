import Early.CoverSearch

/-! Splitting the kernel calculation by the initial segment of the
ordered list of divisors. Each binary digit records whether we include
the corresponding modulus. Equal support systems stay in the same
group, so both counts are additive in these splits. -/
namespace Early.Cover.Table

structure Work where
  ms : List ℕ
  k : ℕ
  nodes : List Node

def Work.run (M : ℕ) (w : Work) := search M w.ms w.k w.nodes

def child (M : ℕ) (b : Bool) : Work → Work
  | ⟨m::ms,k+1,ss⟩ =>
    let us := ss.filter (active M (k+1) (m::ms))
    if us.isEmpty || ms.length < k then ⟨[],0,[]⟩
    else if b then ⟨ms,k,extend M m us⟩ else ⟨ms,k+1,us⟩
  | w => if b then ⟨[],0,[]⟩ else w

def part (M k : ℕ) : List Bool → Work
  | [] => ⟨mods M,k,[start M]⟩
  | b::bs => child M b (part M k bs)

def tally (M k : ℕ) (bs : List Bool) := count ((part M k bs).run M)

theorem count_append (g h : List (List Code)) : count (g ++ h) = count g + count h := by
  simp [count,Prod.mk_add_mk]

theorem branch (M : ℕ) (w : Work) :
    w.run M = (child M false w).run M ++ (child M true w).run M := by
  rcases w with ⟨_|⟨m,ms⟩,_|k,ss⟩
  all_goals simp only [Work.run,child,Bool.false_eq_true,if_false,if_true]
  all_goals try simp [search]
  split <;> simp [search]

theorem split (M k : ℕ) (bs : List Bool) :
    tally M k bs = tally M k (false::bs) + tally M k (true::bs) := by
  rw [tally,branch,count_append]
  rfl

theorem of_split {M k : ℕ} {bs : List Bool} {a b c d : ℕ}
    (hl : tally M k (false::bs) = (a,b)) (hr : tally M k (true::bs) = (c,d)) :
    tally M k bs = (a+c,b+d) := by
  rw [split,hl,hr]
  rfl

end Early.Cover.Table
