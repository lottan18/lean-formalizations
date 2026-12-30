import Early.CoverTally

/-! Supplementary columns of Table 1. A binary set records attained
multiplicities or largest moduli. This permits the same kernel
calculation to check the totals and both sets of attained values. -/
open Finset
namespace Early.Cover.Table

def maximum (C : Code) : ℕ := (C.map Prod.snd).foldr max 0
def top (g : List Code) : ℕ := maximum (g.headD [])

def bits (l : List ℕ) : ℕ := l.foldr (fun i b => 2^i ||| b) 0

abbrev Data := (ℕ × ℕ) × ℕ × ℕ

def profile (gs : List (List Code)) : Data :=
  (count gs,bits (gs.map List.length),bits (gs.map top))

def joinData (a b : Data) : Data :=
  (a.1 + b.1,a.2.1 ||| b.2.1,a.2.2 ||| b.2.2)

def record (M k : ℕ) (bs : List Bool) := profile ((part M k bs).run M)

theorem bits_mem (l : List ℕ) (n : ℕ) : (bits l).testBit n = true ↔ n ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons x l ih =>
    change (2^x ||| bits l).testBit n = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons,eq_comm]

theorem maximum_eq (C : Code) : maximum C = C.toFinset.sup Prod.snd := by
  induction C with
  | nil => simp [maximum]
  | cons c C ih =>
    rw [List.toFinset_cons,sup_insert,←ih]
    rfl

theorem support_maximum {C D : Code} (h : C.toFinset.image Prod.snd = D.toFinset.image Prod.snd) :
    maximum C = maximum D := by
  have he (E : Code) : maximum E = (E.toFinset.image Prod.snd).sup id := by
    rw [maximum_eq,sup_image]; rfl
  rw [he C,h,←he D]

theorem bits_append (l r : List ℕ) : bits (l ++ r) = bits l ||| bits r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff,Nat.testBit_or,Bool.or_eq_true,bits_mem,bits_mem,bits_mem,List.mem_append]

theorem profile_append (g h : List (List Code)) :
    profile (g ++ h) = joinData (profile g) (profile h) := by
  simp only [profile,joinData,count_append,List.map_append,bits_append]

theorem split_data {M k : ℕ} {bs : List Bool} {a b : Data}
    (hl : record M k (false::bs) = a) (hr : record M k (true::bs) = b) :
    record M k bs = joinData a b := by
  rw [←hl,←hr,record,branch,profile_append]
  rfl

theorem counts {M k : ℕ} {bs : List Bool} {a : Data} (h : record M k bs = a) :
    tally M k bs = a.1 := congrArg Prod.fst h

end Early.Cover.Table
