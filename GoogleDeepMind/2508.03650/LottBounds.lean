import LottTable

/-!
# Bounds for each row of the square-difference table

Where the upper endpoint is still open, subdivide the interval and apply the
previously verified entries. If the two possible cuts are a square apart, one
of the cuts is missing. The last line of each deduction records the two lengths.
-/

open Papers.arxiv_2508_03650
namespace Lott.SquareTable

private theorem combine {m n i j : ℕ}
    (hm : forbidDiffMax posSquareSet m ≤ i) (hn : forbidDiffMax posSquareSet n ≤ j) :
    forbidDiffMax posSquareSet (m+n) ≤ i+j :=
  (forbidDiffMax_add_le _ m n).trans (Nat.add_le_add hm hn)

private theorem apart {m n i j : ℕ}
    (hm : forbidDiffMax posSquareSet m ≤ i) (hn : forbidDiffMax posSquareSet n ≤ j)
    (h : (n : ℤ) - m ∈ posSquareSet) :
    forbidDiffMax posSquareSet (m+n+1) ≤ i+j :=
  (square_gap h).trans (Nat.add_le_add hm hn)

private theorem piece5 : forbidDiffMax posSquareSet 5 ≤ 2 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem piece222 : forbidDiffMax posSquareSet 222 ≤ 45 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem piece227 : forbidDiffMax posSquareSet 227 ≤ 47 :=
  combine piece5 piece222

private theorem piece2 : forbidDiffMax posSquareSet 2 ≤ 1 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem piece230 : forbidDiffMax posSquareSet 230 ≤ 48 :=
  apart piece2 piece227 ((mem_posSquareSet_iff _).mpr ⟨15, by decide, by decide⟩)

private theorem piece232 : forbidDiffMax posSquareSet 232 ≤ 49 :=
  combine piece2 piece230

private theorem piece236 : forbidDiffMax posSquareSet 236 ≤ 50 :=
  apart piece5 piece230 ((mem_posSquareSet_iff _).mpr ⟨15, by decide, by decide⟩)

private theorem piece238 : forbidDiffMax posSquareSet 238 ≤ 51 :=
  combine piece2 piece236

private theorem piece241 : forbidDiffMax posSquareSet 241 ≤ 52 :=
  combine piece5 piece236

private theorem piece47 : forbidDiffMax posSquareSet 47 ≤ 13 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem piece198 : forbidDiffMax posSquareSet 198 ≤ 40 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem piece245 : forbidDiffMax posSquareSet 245 ≤ 53 :=
  combine piece47 piece198

private theorem piece34 : forbidDiffMax posSquareSet 34 ≤ 10 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem piece218 : forbidDiffMax posSquareSet 218 ≤ 44 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem piece252 : forbidDiffMax posSquareSet 252 ≤ 54 :=
  combine piece34 piece218

private theorem piece256 : forbidDiffMax posSquareSet 256 ≤ 55 :=
  combine piece34 piece222

private theorem piece65 : forbidDiffMax posSquareSet 65 ≤ 16 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem piece263 : forbidDiffMax posSquareSet 263 ≤ 56 :=
  combine piece65 piece198

private theorem piece202 : forbidDiffMax posSquareSet 202 ≤ 41 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem piece267 : forbidDiffMax posSquareSet 267 ≤ 57 :=
  combine piece65 piece202

private theorem piece52 : forbidDiffMax posSquareSet 52 ≤ 14 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem piece270 : forbidDiffMax posSquareSet 270 ≤ 58 :=
  combine piece52 piece218

private theorem piece57 : forbidDiffMax posSquareSet 57 ≤ 15 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem piece275 : forbidDiffMax posSquareSet 275 ≤ 59 :=
  combine piece57 piece218

private theorem piece283 : forbidDiffMax posSquareSet 283 ≤ 60 :=
  combine piece65 piece218

private theorem piece287 : forbidDiffMax posSquareSet 287 ≤ 61 :=
  combine piece65 piece222

private theorem piece289 : forbidDiffMax posSquareSet 289 ≤ 62 :=
  combine piece2 piece287

private theorem piece96 : forbidDiffMax posSquareSet 96 ≤ 23 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem piece294 : forbidDiffMax posSquareSet 294 ≤ 63 :=
  combine piece96 piece198

private theorem piece101 : forbidDiffMax posSquareSet 101 ≤ 24 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem piece299 : forbidDiffMax posSquareSet 299 ≤ 64 :=
  combine piece101 piece198

private theorem piece1 : forbidDiffMax posSquareSet 1 ≤ 1 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem piece300 : forbidDiffMax posSquareSet 300 ≤ 65 :=
  combine piece1 piece299

/-- Upper bound on [1, 300]. No claim is made about the value outside that range. -/
def checkedUpper (N : ℕ) : ℕ :=
  if N ≤ 224 then value N else
  if N ≤ 227 then 47 else
  if N ≤ 230 then 48 else
  if N ≤ 232 then 49 else
  if N ≤ 236 then 50 else
  if N ≤ 238 then 51 else
  if N ≤ 241 then 52 else
  if N ≤ 245 then 53 else
  if N ≤ 252 then 54 else
  if N ≤ 256 then 55 else
  if N ≤ 263 then 56 else
  if N ≤ 267 then 57 else
  if N ≤ 270 then 58 else
  if N ≤ 275 then 59 else
  if N ≤ 283 then 60 else
  if N ≤ 287 then 61 else
  if N ≤ 289 then 62 else
  if N ≤ 294 then 63 else
  if N ≤ 299 then 64 else
  65

private theorem step {N k t a : ℕ}
    (h : N ≤ a → forbidDiffMax posSquareSet N ≤ k)
    (ht : forbidDiffMax posSquareSet N ≤ t) :
    forbidDiffMax posSquareSet N ≤ (if N ≤ a then k else t) := by
  split
  · exact h ‹_›
  · exact ht

set_option maxHeartbeats 3000000 in
theorem checked_bounds {N : ℕ} (hp : 1 ≤ N) (hN : N ≤ 300) :
    value N ≤ forbidDiffMax posSquareSet N ∧
    forbidDiffMax posSquareSet N ≤ checkedUpper N := by
  refine ⟨lower hp, ?_⟩
  unfold checkedUpper
  refine step (fun h => (exact_prefix hp h).le) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece227) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece230) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece232) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece236) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece238) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece241) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece245) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece252) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece256) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece263) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece267) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece270) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece275) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece283) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece287) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece289) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece294) ?_
  refine step (fun h => (forbidDiffMax_mono _ h).trans piece299) ?_
  exact (forbidDiffMax_mono _ hN).trans piece300

end Lott.SquareTable

#print axioms Lott.SquareTable.checked_bounds

open Lott.SquareTable in
#eval IO.println <| String.intercalate "\n" ((List.range 300).map fun i =>
  s!"{i+1},{value (i+1)},{checkedUpper (i+1)}")

