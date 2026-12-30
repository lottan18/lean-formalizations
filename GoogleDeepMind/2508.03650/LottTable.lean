import Lott292.Reduce
import Lott268.Reduce
import Lott265.Reduce
import Lott222.Reduce
import Lott218.Reduce
import Lott205.Reduce
import Lott202.Reduce
import Lott198.Reduce
import LottUpper188
import LottUpper143
import LottUpper163
import Papers.arxiv_2508_03650.CliqueCascade
import Papers.arxiv_2508_03650.TableCertDefs
import Mathlib.Tactic.Linarith

/-!
# Square differences, Table 1

Additional checks for Christian Dean, Haley Havard, Elizabeth Hawkins, Patch Heard,
Andrew Lott and Alex Rice, *Notes and computations on forbidden differences*,
[arXiv:2508.03650v1](https://arxiv.org/abs/2508.03650v1), §4, Table 1.
The paper is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
These additional proofs use Google DeepMind's formalization of the paper, in
particular the monotonicity, subadditivity, certificate verifier and earlier table entries.

Only one example in this part of the table is printed in the paper. We retain its
54-element witness at 269. At the remaining left endpoints, the lists here need
not be the same maximum cliques returned by the paper's search. The kernel checks
their cardinality, range and differences directly. No search program is trusted. The additional upper bounds use the same
zero-neighborhood reduction with a different branch order and clique covers.
-/

open Papers.arxiv_2508_03650

namespace Lott.SquareTable

private def squares : ℕ := 0x2000000010000000200000010000002000001000002000010000200010002001002010212

set_option exponentiation.threshold 320 in
private theorem small_square {n : ℕ} (hn : 0 < n) (hu : n < 18) :
    natBit squares (n ^ 2) = true := by
  have h : (List.range 18).all (fun j => decide (j = 0) || natBit squares (j ^ 2)) = true :=
    by decide
  simpa [hn.ne'] using List.all_eq_true.mp h n (List.mem_range.mpr hu)

private def check (N k : ℕ) (L : List ℕ) : Bool :=
  decide (L.length = k) && decide L.Nodup &&
    L.all (fun a => decide (1 ≤ a ∧ a ≤ N) && L.all (fun b => !natBit squares (a - b)))

private theorem lower_of_check {N k : ℕ} (L : List ℕ) (hn : N ≤ 300)
    (h : check N k L = true) : k ≤ forbidDiffMax posSquareSet N := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨hlen, hnodup⟩, hall⟩ := h
  rw [← hlen, ← List.toFinset_card_of_nodup hnodup]
  refine card_le_forbidDiffMax (fun a ha => Finset.mem_Icc.mpr
    (hall a (List.mem_toFinset.mp ha)).1) ?_
  rw [isDiffFreeFinset_def]
  intro a ha b hb _ hbad
  obtain ⟨n, hp, he⟩ := (mem_posSquareSet_iff _).mp hbad
  have he' : a = b + n ^ 2 := by
    rw [← Int.natCast_pow] at he
    omega
  obtain ⟨⟨_, ha'⟩, hdiff⟩ := hall a (List.mem_toFinset.mp ha)
  have hu : n < 18 := by
    by_contra! hc
    nlinarith
  have hf := hdiff b (List.mem_toFinset.mp hb)
  rw [he', Nat.add_sub_cancel_left, small_square hp hu] at hf
  contradiction

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower73 : 20 ≤ forbidDiffMax posSquareSet 73 :=
  lower_of_check
    [1, 3, 6, 8, 11, 13, 16, 18, 21, 23, 51, 53, 56, 58, 61, 63, 66,
     68, 71, 73] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower81 : 21 ≤ forbidDiffMax posSquareSet 81 :=
  lower_of_check
    [1, 3, 6, 8, 11, 14, 16, 21, 29, 34, 40, 48, 51, 53, 61, 66, 68,
     71, 74, 79, 81] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower86 : 22 ≤ forbidDiffMax posSquareSet 86 :=
  lower_of_check
    [1, 3, 6, 8, 14, 16, 21, 27, 29, 34, 40, 47, 53, 58, 60, 66, 68,
     71, 73, 79, 81, 86] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower92 : 23 ≤ forbidDiffMax posSquareSet 92 :=
  lower_of_check
    [1, 3, 6, 8, 14, 16, 21, 27, 29, 34, 40, 47, 53, 58, 60, 66, 68,
     71, 73, 79, 81, 86, 92] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower97 : 24 ≤ forbidDiffMax posSquareSet 97 :=
  lower_of_check
    [1, 3, 6, 8, 13, 18, 20, 23, 25, 30, 35, 40, 58, 63, 68, 73, 75,
     78, 80, 85, 90, 92, 95, 97] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower102 : 25 ≤ forbidDiffMax posSquareSet 102 :=
  lower_of_check
    [1, 3, 6, 8, 13, 18, 20, 23, 25, 30, 35, 40, 58, 63, 68, 73, 78,
     80, 85, 90, 92, 95, 97, 100, 102] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower107 : 26 ≤ forbidDiffMax posSquareSet 107 :=
  lower_of_check
    [1, 3, 6, 8, 11, 13, 18, 23, 25, 30, 35, 40, 45, 63, 68, 73, 78,
     83, 85, 90, 95, 97, 100, 102, 105, 107] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower112 : 27 ≤ forbidDiffMax posSquareSet 112 :=
  lower_of_check
    [1, 3, 6, 8, 13, 18, 20, 23, 25, 30, 40, 47, 58, 60, 68, 71, 73,
     78, 90, 92, 95, 97, 100, 102, 105, 110, 112] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower118 : 28 ≤ forbidDiffMax posSquareSet 118 :=
  lower_of_check
    [1, 3, 8, 14, 16, 21, 27, 34, 40, 42, 45, 47, 53, 55, 60, 66, 68,
     73, 79, 87, 90, 92, 100, 105, 107, 110, 113, 118] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower120 : 29 ≤ forbidDiffMax posSquareSet 120 :=
  lower_of_check
    [1, 3, 8, 11, 14, 16, 21, 29, 31, 34, 42, 48, 53, 55, 61, 66, 68,
     74, 76, 79, 81, 87, 94, 100, 105, 107, 113, 118, 120] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower125 : 30 ≤ forbidDiffMax posSquareSet 125 :=
  lower_of_check
    [1, 3, 8, 14, 16, 21, 27, 29, 34, 40, 42, 47, 53, 55, 60, 66, 68,
     73, 79, 81, 87, 92, 94, 99, 105, 107, 113, 118, 120, 125] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower131 : 31 ≤ forbidDiffMax posSquareSet 131 :=
  lower_of_check
    [1, 3, 8, 14, 16, 21, 27, 29, 34, 40, 42, 47, 53, 55, 60, 66, 68,
     74, 79, 81, 87, 92, 94, 100, 105, 107, 113, 118, 120, 126, 131] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower133 : 32 ≤ forbidDiffMax posSquareSet 133 :=
  lower_of_check
    [1, 3, 8, 14, 16, 21, 27, 29, 34, 40, 42, 47, 53, 55, 60, 66, 68,
     74, 79, 81, 87, 92, 94, 100, 105, 107, 113, 118, 120, 126, 131, 133] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower138 : 33 ≤ forbidDiffMax posSquareSet 138 :=
  lower_of_check
    [1, 3, 6, 8, 13, 16, 21, 27, 34, 40, 47, 53, 58, 60, 66, 68, 71,
     73, 79, 81, 86, 92, 99, 105, 110, 112, 118, 123, 125, 131, 133, 136, 138] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower144 : 34 ≤ forbidDiffMax posSquareSet 144 :=
  lower_of_check
    [1, 3, 6, 8, 14, 16, 21, 27, 29, 34, 40, 47, 53, 58, 60, 66, 68,
     71, 73, 79, 81, 86, 92, 99, 105, 112, 118, 123, 126, 131, 133, 136, 138, 144] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower146 : 35 ≤ forbidDiffMax posSquareSet 146 :=
  lower_of_check
    [1, 3, 6, 8, 14, 16, 21, 27, 29, 34, 40, 47, 53, 60, 66, 68, 71,
     73, 79, 81, 86, 92, 94, 99, 105, 112, 118, 123, 126, 131, 133, 136, 138, 144,
     146] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower151 : 36 ≤ forbidDiffMax posSquareSet 151 :=
  lower_of_check
    [1, 3, 6, 8, 14, 16, 21, 27, 29, 34, 40, 47, 53, 60, 66, 68, 71,
     73, 79, 81, 86, 92, 94, 99, 105, 112, 118, 123, 125, 131, 133, 136, 138, 144,
     146, 151] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower157 : 37 ≤ forbidDiffMax posSquareSet 157 :=
  lower_of_check
    [1, 3, 6, 8, 14, 16, 21, 27, 29, 34, 40, 47, 53, 60, 66, 68, 71,
     73, 79, 81, 86, 92, 94, 99, 105, 112, 118, 123, 125, 131, 133, 136, 138, 144,
     146, 151, 157] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower159 : 38 ≤ forbidDiffMax posSquareSet 159 :=
  lower_of_check
    [1, 3, 8, 14, 16, 21, 27, 29, 34, 40, 42, 47, 53, 55, 60, 66, 68,
     73, 79, 81, 86, 92, 94, 99, 105, 107, 113, 118, 120, 125, 131, 133, 139, 144,
     146, 151, 157, 159] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower164 : 39 ≤ forbidDiffMax posSquareSet 164 :=
  lower_of_check
    [1, 3, 8, 14, 16, 21, 27, 29, 34, 40, 42, 47, 53, 55, 60, 66, 68,
     73, 79, 81, 86, 92, 94, 99, 105, 107, 112, 118, 120, 125, 131, 133, 138, 144,
     146, 151, 157, 159, 164] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower189 : 40 ≤ forbidDiffMax posSquareSet 189 :=
  lower_of_check
    [1, 4, 6, 14, 25, 27, 33, 38, 44, 46, 51, 57, 59, 64, 72, 77, 79,
     90, 92, 98, 103, 105, 111, 116, 118, 124, 129, 131, 137, 142, 155, 161, 163, 166,
     168, 174, 176, 181, 187, 189] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower199 : 41 ≤ forbidDiffMax posSquareSet 199 :=
  lower_of_check
    [1, 6, 8, 11, 13, 32, 34, 39, 45, 53, 56, 58, 63, 66, 71, 73, 76,
     84, 90, 97, 104, 114, 119, 121, 131, 136, 138, 141, 143, 149, 151, 162, 164, 169,
     181, 186, 188, 191, 193, 196, 199] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower203 : 42 ≤ forbidDiffMax posSquareSet 203 :=
  lower_of_check
    [1, 3, 6, 11, 13, 16, 18, 21, 23, 53, 56, 58, 61, 63, 66, 68, 71,
     73, 76, 90, 108, 114, 128, 131, 136, 138, 141, 143, 146, 148, 151, 169, 181, 183,
     186, 188, 191, 193, 196, 198, 201, 203] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower206 : 43 ≤ forbidDiffMax posSquareSet 206 :=
  lower_of_check
    [1, 4, 6, 9, 11, 14, 16, 19, 21, 24, 38, 51, 59, 61, 64, 66, 69,
     71, 79, 81, 93, 99, 112, 126, 134, 136, 139, 141, 144, 146, 149, 154, 156, 167,
     184, 186, 189, 191, 194, 196, 201, 204, 206] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower208 : 44 ≤ forbidDiffMax posSquareSet 208 :=
  lower_of_check
    [1, 3, 6, 8, 11, 13, 16, 18, 21, 23, 40, 51, 53, 61, 63, 66, 68,
     71, 73, 81, 83, 95, 114, 126, 128, 136, 138, 141, 143, 146, 148, 156, 158, 169,
     186, 188, 191, 193, 196, 198, 201, 203, 206, 208] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower219 : 45 ≤ forbidDiffMax posSquareSet 219 :=
  lower_of_check
    [1, 4, 6, 9, 11, 14, 16, 28, 33, 35, 46, 48, 54, 56, 59, 66, 76,
     83, 86, 89, 94, 100, 107, 113, 121, 124, 131, 134, 139, 141, 144, 151, 161, 163,
     168, 174, 182, 196, 201, 206, 209, 211, 214, 216, 219] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower223 : 46 ≤ forbidDiffMax posSquareSet 223 :=
  lower_of_check
    [1, 3, 6, 11, 16, 18, 21, 23, 33, 35, 38, 56, 61, 66, 73, 76, 78,
     83, 88, 90, 93, 96, 107, 117, 128, 131, 134, 136, 141, 146, 148, 151, 158, 163,
     168, 186, 189, 201, 203, 206, 208, 213, 216, 218, 221, 223] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower236 : 47 ≤ forbidDiffMax posSquareSet 236 :=
  lower_of_check
    [1, 7, 9, 12, 14, 19, 29, 31, 42, 49, 52, 57, 59, 62, 72, 79, 86,
     89, 94, 96, 99, 117, 120, 127, 134, 137, 139, 144, 147, 154, 161, 168, 171, 174,
     182, 185, 192, 195, 202, 209, 212, 214, 219, 222, 224, 229, 236] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower242 : 48 ≤ forbidDiffMax posSquareSet 242 :=
  lower_of_check
    [1, 6, 11, 19, 21, 24, 32, 34, 39, 45, 52, 62, 67, 69, 79, 86, 89,
     91, 97, 99, 110, 112, 117, 123, 130, 136, 144, 147, 149, 154, 164, 171, 177, 182,
     184, 192, 195, 205, 216, 219, 222, 224, 227, 229, 234, 237, 239, 242] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower248 : 49 ≤ forbidDiffMax posSquareSet 248 :=
  lower_of_check
    [1, 3, 6, 9, 14, 16, 21, 27, 33, 38, 40, 53, 59, 61, 64, 71, 81,
     83, 88, 98, 105, 112, 115, 118, 126, 129, 136, 139, 144, 146, 149, 156, 163, 166,
     168, 173, 187, 194, 201, 206, 211, 214, 216, 221, 224, 235, 238, 245, 248] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower253 : 50 ≤ forbidDiffMax posSquareSet 253 :=
  lower_of_check
    [1, 3, 6, 8, 11, 14, 25, 32, 35, 38, 43, 46, 49, 56, 73, 80, 83,
     86, 88, 91, 94, 115, 118, 121, 123, 126, 128, 133, 136, 160, 163, 166, 168, 171,
     178, 181, 198, 205, 208, 211, 216, 219, 222, 229, 240, 243, 246, 248, 251, 253] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower258 : 51 ≤ forbidDiffMax posSquareSet 258 :=
  lower_of_check
    [1, 3, 6, 8, 11, 14, 16, 34, 40, 46, 48, 51, 53, 61, 66, 68, 81,
     88, 94, 96, 99, 118, 126, 128, 131, 133, 136, 139, 141, 159, 165, 171, 173, 176,
     179, 186, 193, 206, 213, 216, 219, 221, 224, 227, 234, 245, 248, 251, 253, 256, 258] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower263 : 52 ≤ forbidDiffMax posSquareSet 263 :=
  lower_of_check
    [1, 3, 6, 8, 11, 13, 18, 25, 30, 35, 45, 48, 53, 56, 63, 76, 83,
     86, 91, 93, 104, 110, 115, 121, 123, 128, 136, 141, 143, 149, 154, 160, 171, 173,
     178, 181, 188, 195, 201, 208, 216, 219, 229, 234, 239, 246, 251, 253, 256, 258, 261,
     263] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower266 : 53 ≤ forbidDiffMax posSquareSet 266 :=
  lower_of_check
    [1, 4, 6, 9, 11, 14, 16, 21, 28, 33, 38, 48, 51, 56, 59, 66, 79,
     86, 89, 94, 96, 107, 113, 118, 124, 126, 131, 139, 144, 146, 152, 157, 163, 174,
     176, 181, 184, 191, 198, 204, 211, 219, 222, 232, 237, 242, 249, 254, 256, 259, 261,
     264, 266] (by decide) (by decide)

theorem lower269 : 54 ≤ forbidDiffMax posSquareSet 269 :=
  fiftyFour_le_forbidDiffMax_posSquareSet le_rfl

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower283 : 55 ≤ forbidDiffMax posSquareSet 283 :=
  lower_of_check
    [1, 8, 13, 15, 18, 23, 25, 28, 30, 36, 42, 56, 63, 68, 70, 73, 75,
     83, 90, 103, 110, 116, 121, 133, 138, 140, 143, 148, 150, 153, 155, 161, 181, 188,
     193, 195, 198, 201, 208, 215, 222, 228, 235, 241, 246, 249, 256, 263, 268, 270, 273,
     275, 278, 280, 283] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower285 : 56 ≤ forbidDiffMax posSquareSet 285 :=
  lower_of_check
    [1, 3, 6, 9, 11, 16, 23, 30, 33, 38, 40, 43, 51, 57, 71, 78, 81,
     83, 86, 88, 91, 98, 105, 118, 126, 128, 131, 136, 146, 148, 158, 163, 165, 168,
     176, 189, 196, 203, 206, 208, 211, 213, 216, 223, 237, 243, 251, 254, 256, 261, 264,
     266, 271, 278, 283, 285] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower288 : 57 ≤ forbidDiffMax posSquareSet 288 :=
  lower_of_check
    [1, 4, 6, 11, 18, 23, 25, 28, 33, 35, 38, 46, 52, 66, 73, 76, 78,
     81, 83, 86, 93, 100, 113, 121, 124, 126, 131, 141, 143, 153, 158, 161, 163, 171,
     184, 191, 198, 201, 203, 206, 208, 211, 218, 232, 238, 246, 249, 251, 256, 259, 266,
     273, 278, 280, 283, 286, 288] (by decide) (by decide)

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 320 in
theorem lower293 : 58 ≤ forbidDiffMax posSquareSet 293 :=
  lower_of_check
    [1, 3, 6, 9, 11, 16, 23, 30, 33, 38, 40, 43, 51, 57, 71, 78, 81,
     83, 88, 91, 98, 105, 118, 126, 128, 131, 136, 146, 148, 158, 163, 165, 168, 176,
     189, 196, 203, 206, 208, 211, 213, 216, 223, 230, 237, 243, 251, 254, 256, 261, 264,
     271, 278, 283, 285, 288, 291, 293] (by decide) (by decide)

/-- Table 1 on the interval from 1 to 300. -/
def value (N : ℕ) : ℕ :=
  if 293 ≤ N then 58 else
  if 288 ≤ N then 57 else
  if 285 ≤ N then 56 else
  if 283 ≤ N then 55 else
  if 269 ≤ N then 54 else
  if 266 ≤ N then 53 else
  if 263 ≤ N then 52 else
  if 258 ≤ N then 51 else
  if 253 ≤ N then 50 else
  if 248 ≤ N then 49 else
  if 242 ≤ N then 48 else
  if 236 ≤ N then 47 else
  if 223 ≤ N then 46 else
  if 219 ≤ N then 45 else
  if 208 ≤ N then 44 else
  if 206 ≤ N then 43 else
  if 203 ≤ N then 42 else
  if 199 ≤ N then 41 else
  if 189 ≤ N then 40 else
  if 164 ≤ N then 39 else
  if 159 ≤ N then 38 else
  if 157 ≤ N then 37 else
  if 151 ≤ N then 36 else
  if 146 ≤ N then 35 else
  if 144 ≤ N then 34 else
  if 138 ≤ N then 33 else
  if 133 ≤ N then 32 else
  if 131 ≤ N then 31 else
  if 125 ≤ N then 30 else
  if 120 ≤ N then 29 else
  if 118 ≤ N then 28 else
  if 112 ≤ N then 27 else
  if 107 ≤ N then 26 else
  if 102 ≤ N then 25 else
  if 97 ≤ N then 24 else
  if 92 ≤ N then 23 else
  if 86 ≤ N then 22 else
  if 81 ≤ N then 21 else
  if 73 ≤ N then 20 else
  table1SquareValue N

private theorem by_left_endpoint {N a k t : ℕ}
    (h : k ≤ forbidDiffMax posSquareSet a)
    (h' : N < a → t ≤ forbidDiffMax posSquareSet N) :
    (if a ≤ N then k else t) ≤ forbidDiffMax posSquareSet N := by
  split
  · exact h.trans (forbidDiffMax_mono _ ‹a ≤ N›)
  · exact h' (by omega)

/-- Every listed value is attained as the cardinality of a square-difference-free
set, or is bounded by that cardinality. -/
theorem lower {N : ℕ} (hN : 1 ≤ N) : value N ≤ forbidDiffMax posSquareSet N := by
  unfold value
  refine by_left_endpoint lower293 (fun _ => ?_)
  refine by_left_endpoint lower288 (fun _ => ?_)
  refine by_left_endpoint lower285 (fun _ => ?_)
  refine by_left_endpoint lower283 (fun _ => ?_)
  refine by_left_endpoint lower269 (fun _ => ?_)
  refine by_left_endpoint lower266 (fun _ => ?_)
  refine by_left_endpoint lower263 (fun _ => ?_)
  refine by_left_endpoint lower258 (fun _ => ?_)
  refine by_left_endpoint lower253 (fun _ => ?_)
  refine by_left_endpoint lower248 (fun _ => ?_)
  refine by_left_endpoint lower242 (fun _ => ?_)
  refine by_left_endpoint lower236 (fun _ => ?_)
  refine by_left_endpoint lower223 (fun _ => ?_)
  refine by_left_endpoint lower219 (fun _ => ?_)
  refine by_left_endpoint lower208 (fun _ => ?_)
  refine by_left_endpoint lower206 (fun _ => ?_)
  refine by_left_endpoint lower203 (fun _ => ?_)
  refine by_left_endpoint lower199 (fun _ => ?_)
  refine by_left_endpoint lower189 (fun _ => ?_)
  refine by_left_endpoint lower164 (fun _ => ?_)
  refine by_left_endpoint lower159 (fun _ => ?_)
  refine by_left_endpoint lower157 (fun _ => ?_)
  refine by_left_endpoint lower151 (fun _ => ?_)
  refine by_left_endpoint lower146 (fun _ => ?_)
  refine by_left_endpoint lower144 (fun _ => ?_)
  refine by_left_endpoint lower138 (fun _ => ?_)
  refine by_left_endpoint lower133 (fun _ => ?_)
  refine by_left_endpoint lower131 (fun _ => ?_)
  refine by_left_endpoint lower125 (fun _ => ?_)
  refine by_left_endpoint lower120 (fun _ => ?_)
  refine by_left_endpoint lower118 (fun _ => ?_)
  refine by_left_endpoint lower112 (fun _ => ?_)
  refine by_left_endpoint lower107 (fun _ => ?_)
  refine by_left_endpoint lower102 (fun _ => ?_)
  refine by_left_endpoint lower97 (fun _ => ?_)
  refine by_left_endpoint lower92 (fun _ => ?_)
  refine by_left_endpoint lower86 (fun _ => ?_)
  refine by_left_endpoint lower81 (fun _ => ?_)
  refine by_left_endpoint lower73 (fun hn => ?_)
  exact (forbidDiffMax_posSquareSet_eq_table1SquareValue hN (by omega)).ge

/-- A missing point between two intervals lets us use the sum of the two local bounds. -/
private theorem cut {m n : ℕ} {A : Finset ℕ}
    (hs : A ⊆ Finset.Icc 1 (m + n + 1)) (ha : IsDiffFreeFinset posSquareSet A)
    (hp : m + 1 ∉ A) :
    A.card ≤ forbidDiffMax posSquareSet m + forbidDiffMax posSquareSet n := by
  let T := A.filter (fun x => ¬x ≤ m)
  have ht (x : ℕ) (hx : x ∈ T) : m + 1 < x := by
    have h := Finset.mem_filter.mp hx
    have : x ≠ m + 1 := fun he => hp (he ▸ h.1)
    omega
  have hinj : Set.InjOn (fun x => x - (m + 1)) (T : Set ℕ) := by
    intro x hx y hy h
    have := ht x hx
    have := ht y hy
    dsimp at h
    omega
  rw [← Finset.card_filter_add_card_filter_not (fun x => x ≤ m)]
  apply Nat.add_le_add
  · refine card_le_forbidDiffMax ?_ (ha.subset (Finset.filter_subset _ _))
    intro x hx
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs h)).1, h'⟩
  · change T.card ≤ _
    rw [← Finset.card_image_of_injOn hinj]
    have hT : IsDiffFreeFinset posSquareSet T := ha.subset (Finset.filter_subset _ _)
    refine card_le_forbidDiffMax ?_ (hT.shift_sub _ (fun x hx => (ht x hx).le))
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have := ht x hx
    have := (Finset.mem_Icc.mp (hs (Finset.mem_filter.mp hx).1)).2
    exact Finset.mem_Icc.mpr (by omega)

/-- If the two possible cut points are a square apart, one of them is missing.
This saves one point relative to subadditivity at the same pair of lengths. -/
theorem square_gap {m n : ℕ} (hd : (n : ℤ) - m ∈ posSquareSet) :
    forbidDiffMax posSquareSet (m + n + 1) ≤
      forbidDiffMax posSquareSet m + forbidDiffMax posSquareSet n := by
  rw [forbidDiffMax_le_iff]
  intro A hs ha
  by_cases h : m + 1 ∈ A
  · have hp : n + 1 ∉ A := by
      intro h'
      have := pos_of_mem_posSquareSet hd
      have hne : n + 1 ≠ m + 1 := by omega
      apply ((isDiffFreeFinset_def _ _).mp ha) (n + 1) h' (m + 1) h hne
      simpa using hd
    rw [Nat.add_comm m n] at hs
    rw [Nat.add_comm]
    exact cut hs ha hp
  · exact cut hs ha h

private theorem plus {m n i j : ℕ}
    (hm : forbidDiffMax posSquareSet m ≤ i) (hn : forbidDiffMax posSquareSet n ≤ j) :
    forbidDiffMax posSquareSet (m + n) ≤ i + j :=
  (forbidDiffMax_add_le posSquareSet m n).trans (Nat.add_le_add hm hn)

private theorem upper2 : forbidDiffMax posSquareSet 2 ≤ 1 := by
  rw [forbidDiffMax_posSquareSet_eq_table1SquareValue (by decide) (by decide),
    table1SquareValue_def]
  decide

private theorem upper5 : forbidDiffMax posSquareSet 5 ≤ 2 := by
  rw [forbidDiffMax_posSquareSet_eq_table1SquareValue (by decide) (by decide),
    table1SquareValue_def]
  decide


theorem upper119 : forbidDiffMax posSquareSet 119 ≤ 28 := plus upper117 upper2

theorem upper132 : forbidDiffMax posSquareSet 132 ≤ 31 := plus upper130 upper2

theorem upper145 : forbidDiffMax posSquareSet 145 ≤ 34 := plus upper143 upper2

theorem upper158 : forbidDiffMax posSquareSet 158 ≤ 37 := plus upper156 upper2

theorem upper165 : forbidDiffMax posSquareSet 165 ≤ 39 := plus upper163 upper2

theorem upper198 : forbidDiffMax posSquareSet 198 ≤ 40 :=
  Proof198.reduce198 upper188

theorem upper202 : forbidDiffMax posSquareSet 202 ≤ 41 :=
  Proof202.reduce202 upper198

theorem upper205 : forbidDiffMax posSquareSet 205 ≤ 42 :=
  Proof205.reduce205 upper198 upper202

theorem upper207 : forbidDiffMax posSquareSet 207 ≤ 43 :=
  plus upper205 upper2

theorem upper218 : forbidDiffMax posSquareSet 218 ≤ 44 :=
  Proof218.reduce218 upper188 upper198 upper202 upper205 upper207

theorem upper222 : forbidDiffMax posSquareSet 222 ≤ 45 :=
  Proof222.reduce222 upper218

theorem upper224 : forbidDiffMax posSquareSet 224 ≤ 46 := plus upper222 upper2

private theorem at_right {N a b k t : ℕ} (hn : N ≤ b)
    (h : forbidDiffMax posSquareSet b ≤ k)
    (h' : N < a → forbidDiffMax posSquareSet N ≤ t) :
    forbidDiffMax posSquareSet N ≤ (if a ≤ N then k else t) := by
  split
  · exact (forbidDiffMax_mono _ hn).trans h
  · exact h' (by omega)

private theorem below {N a k t : ℕ} (hn : N < a)
    (h' : forbidDiffMax posSquareSet N ≤ t) :
    forbidDiffMax posSquareSet N ≤ (if a ≤ N then k else t) := by
  simpa only [ite_eq_right (not_le.mpr hn)] using h'

/-- The exact square-difference column through 224. -/
theorem exact_prefix {N : ℕ} (hp : 1 ≤ N) (hn : N ≤ 224) :
    forbidDiffMax posSquareSet N = value N := by
  refine le_antisymm ?_ (lower hp)
  unfold value
  iterate 12 refine below (by omega) ?_
  refine at_right (by omega) upper224 (fun h224 => ?_)
  refine at_right (by omega) upper222 (fun h222 => ?_)
  refine at_right (by omega) upper218 (fun h218 => ?_)
  refine at_right (by omega) upper207 (fun h207 => ?_)
  refine at_right (by omega) upper205 (fun h205 => ?_)
  refine at_right (by omega) upper202 (fun h202 => ?_)
  refine at_right (by omega) upper198 (fun h198 => ?_)
  refine at_right (by omega) upper188 (fun h188 => ?_)
  refine at_right (by omega) upper163 (fun h163 => ?_)
  refine at_right (by omega) upper158 (fun h158 => ?_)
  refine at_right (by omega) upper156 (fun h156 => ?_)
  refine at_right (by omega) upper150 (fun h150 => ?_)
  refine at_right (by omega) upper145 (fun h145 => ?_)
  refine at_right (by omega) upper143 (fun h143 => ?_)
  refine at_right (by omega) upper137 (fun h137 => ?_)
  refine at_right (by omega) upper132 (fun h132 => ?_)
  refine at_right (by omega) upper130 (fun h130 => ?_)
  refine at_right (by omega) upper124 (fun h124 => ?_)
  refine at_right (by omega) upper119 (fun h119 => ?_)
  refine at_right (by omega) upper117 (fun h117 => ?_)
  refine at_right (by omega) upper111 (fun h111 => ?_)
  refine at_right (by omega) upper106 (fun h106 => ?_)
  refine at_right (by omega) upper101 (fun h101 => ?_)
  refine at_right (by omega) upper96 (fun h96 => ?_)
  refine at_right (by omega) upper91 (fun h91 => ?_)
  refine at_right (by omega) upper85 (fun h85 => ?_)
  refine at_right (by omega) upper80 (fun h80 => ?_)
  exact (forbidDiffMax_posSquareSet_eq_table1SquareValue hp (by omega)).le


private theorem part64 : forbidDiffMax posSquareSet 64 ≤ 16 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem part218 : forbidDiffMax posSquareSet 218 ≤ 44 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem part282 : forbidDiffMax posSquareSet 282 ≤ 60 :=
  plus part64 part218

theorem bounds282 : 54 ≤ forbidDiffMax posSquareSet 282 ∧
    forbidDiffMax posSquareSet 282 ≤ 60 :=
  ⟨(show 54 ≤ value 282 by decide).trans (lower (by decide)), part282⟩

private theorem part1 : forbidDiffMax posSquareSet 1 ≤ 1 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem part101 : forbidDiffMax posSquareSet 101 ≤ 24 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem part198 : forbidDiffMax posSquareSet 198 ≤ 40 :=
  (exact_prefix (by decide) (by decide)).le.trans (by decide)

private theorem part299 : forbidDiffMax posSquareSet 299 ≤ 64 :=
  plus part101 part198

private theorem part300 : forbidDiffMax posSquareSet 300 ≤ 65 :=
  plus part1 part299

theorem bounds300 : 58 ≤ forbidDiffMax posSquareSet 300 ∧
    forbidDiffMax posSquareSet 300 ≤ 65 :=
  ⟨(show 58 ≤ value 300 by decide).trans (lower (by decide)), part300⟩

/-- For the interval highlighted in §4, only the upper endpoint is at issue. -/
theorem highlighted_iff :
    (∀ N, 269 ≤ N → N ≤ 282 → forbidDiffMax posSquareSet N = 54) ↔
      forbidDiffMax posSquareSet 282 ≤ 54 := by
  constructor
  · exact fun h => (h 282 (by decide) le_rfl).le
  · intro h N hl hu
    exact le_antisymm ((forbidDiffMax_mono _ hu).trans h)
      (fiftyFour_le_forbidDiffMax_posSquareSet hl)

/-- Endpoints still needed after composing the certified reductions. -/
def remaining : List (ℕ × ℕ) :=
  [(235, 46), (241, 47), (247, 48), (252, 49), (257, 50), (262, 51), (282, 54), (300, 58)]

private theorem remaining_values :
    remaining.all (fun p => decide (1 ≤ p.1 ∧ p.1 ≤ 300 ∧ value p.1 ≤ p.2)) = true := by
  decide

set_option maxHeartbeats 1200000 in
/-- The full column reduces exactly to the displayed 8 upper bounds.
The equivalence does not assert those remaining bounds. -/
theorem complete_iff :
    (∀ N, 1 ≤ N → N ≤ 300 → forbidDiffMax posSquareSet N = value N) ↔
      ∀ p ∈ remaining, forbidDiffMax posSquareSet p.1 ≤ p.2 := by
  constructor
  · intro he p hp
    obtain ⟨ha, hb, hc⟩ := of_decide_eq_true (List.all_eq_true.mp remaining_values p hp)
    exact (he _ ha hb).le.trans hc
  intro h N hN h300
  have upper235 : forbidDiffMax posSquareSet 235 ≤ 46 :=
    h (235, 46) (by decide)
  have upper241 : forbidDiffMax posSquareSet 241 ≤ 47 :=
    h (241, 47) (by decide)
  have upper247 : forbidDiffMax posSquareSet 247 ≤ 48 :=
    h (247, 48) (by decide)
  have upper252 : forbidDiffMax posSquareSet 252 ≤ 49 :=
    h (252, 49) (by decide)
  have upper257 : forbidDiffMax posSquareSet 257 ≤ 50 :=
    h (257, 50) (by decide)
  have upper262 : forbidDiffMax posSquareSet 262 ≤ 51 :=
    h (262, 51) (by decide)
  have upper265 : forbidDiffMax posSquareSet 265 ≤ 52 :=
    Proof265.reduce265 upper218 upper222 upper235 upper241 upper247 upper252 upper257 upper262
  have upper268 : forbidDiffMax posSquareSet 268 ≤ 53 :=
    Proof268.reduce268 upper218 upper222 upper235 upper241 upper247 upper252 upper257 upper262 upper265
  have upper282 : forbidDiffMax posSquareSet 282 ≤ 54 :=
    h (282, 54) (by decide)
  have upper284 : forbidDiffMax posSquareSet 284 ≤ 55 :=
    plus upper282 upper2
  have upper287 : forbidDiffMax posSquareSet 287 ≤ 56 :=
    plus upper282 upper5
  have upper292 : forbidDiffMax posSquareSet 292 ≤ 57 :=
    Proof292.reduce292 upper282 upper284 upper287
  have upper300 : forbidDiffMax posSquareSet 300 ≤ 58 :=
    h (300, 58) (by decide)
  refine le_antisymm ?_ (lower hN)
  unfold value
  refine at_right (by omega) upper300 (fun h300 => ?_)
  refine at_right (by omega) upper292 (fun h292 => ?_)
  refine at_right (by omega) upper287 (fun h287 => ?_)
  refine at_right (by omega) upper284 (fun h284 => ?_)
  refine at_right (by omega) upper282 (fun h282 => ?_)
  refine at_right (by omega) upper268 (fun h268 => ?_)
  refine at_right (by omega) upper265 (fun h265 => ?_)
  refine at_right (by omega) upper262 (fun h262 => ?_)
  refine at_right (by omega) upper257 (fun h257 => ?_)
  refine at_right (by omega) upper252 (fun h252 => ?_)
  refine at_right (by omega) upper247 (fun h247 => ?_)
  refine at_right (by omega) upper241 (fun h241 => ?_)
  refine at_right (by omega) upper235 (fun h235 => ?_)
  have he := (exact_prefix hN (by omega)).le
  unfold value at he
  iterate 13 rw [ite_eq_right (by omega)] at he
  exact he

end Lott.SquareTable

#print axioms Lott.SquareTable.lower
#print axioms Lott.SquareTable.exact_prefix
#print axioms Lott.SquareTable.bounds282
#print axioms Lott.SquareTable.bounds300
#print axioms Lott.SquareTable.complete_iff
