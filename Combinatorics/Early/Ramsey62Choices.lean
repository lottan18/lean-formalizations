import Early.Ramsey62Columns
import Early.Ramsey62Seen

/-! For a matched position, test all pentagon words at once. Coincidence
of positions has to agree with the matching. A forced edge cannot close
a monochromatic triangle through any vertex in the attaching set. -/

open Finset
namespace Early.Ramsey.FKR.Code

def select : ℕ → ℕ → ℕ → List ℕ
  | 0, offset, mask => if mask = 0 then [] else [offset]
  | k+1, offset, mask =>
    if mask = 0 then [] else
      select k offset (mask % (2^(2^k))) ++ select k (offset+2^k) (mask >>> 2^k)

lemma select_mem {k n mask : ℕ} (hn : n < 2^k) (he : mask.testBit n = true)
    (offset : ℕ) : offset + n ∈ select k offset mask := by
  induction k generalizing n offset mask with
  | zero =>
    have hn' : n = 0 := by omega
    have hm : mask ≠ 0 := by rintro rfl; simp at he
    simp [select,hm,hn']
  | succ k ih =>
    have hm : mask ≠ 0 := by rintro rfl; simp at he
    rw [select,if_neg hm,List.mem_append]
    by_cases h : n < 2^k
    · exact .inl (ih h (by simp [Nat.testBit_mod_two_pow,h,he]) offset)
    right
    have eq := Nat.le_of_not_gt h
    rw [pow_succ] at hn
    rw [← Nat.add_sub_of_le eq,← Nat.add_assoc]
    exact ih (by omega) (by rw [Nat.testBit_shiftRight,Nat.add_sub_of_le eq]; exact he) _

def okay (t u : Bool) (m : Layout) (a b : P) (d : C) :=
  m.all fun r => decide (a = r.1 ∨ b = r.2 ∨
    (table t a r.1).castSucc ≠ d ∨ (table u b r.2).castSucc ≠ d)

def cell (t u : Bool) (m : Layout) (j : D) (a b : P) (k l : K) :=
  if (a,b) ∈ m then column k l 3 else
    Bits.join (fun z : D =>
      if okay t u m a b (project j z) then column k l z.castSucc else 0) [0,1,2]

def choicesMask (t u : Bool) (m : Layout) (r : P × P) (j : D) :=
  Bits.meet (fun k : K => Bits.meet (fun l : K =>
    cell t u m j (ringPos t r.1 j k) (ringPos u r.2 j l) k l)
    (List.finRange 5)) (List.finRange 5)

def choices (t u : Bool) (m : Layout) (r : P × P) (j : D) :=
  select 10 0 (choicesMask t u m r j)

variable {c : Host} {i : C} {x y : V} {φ : D ↪ C} {t u : Bool}
    {L : Chart c i x φ t} {R : Chart c i y φ u} {m : Layout} {a b : P} {d : C}

lemma okay_of_color (h : Good c) (hm : Realizes L R m) (hne : L.v a ≠ R.v b)
    (he : c (L.v a) (R.v b) = paint i φ d) : okay t u m a b d = true := by
  apply List.all_eq_true.mpr
  rintro ⟨p,q⟩ hpq
  apply decide_eq_true
  by_contra! hb
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hb
  have eq := (hm p q).mp hpq
  have h₅ : c (L.v a) (L.v p) = paint i φ d := by
    rw [L.edge a p h₁,← h₃,paint_cast]
  have h₆ : c (R.v b) (L.v p) = paint i φ d := by
    rw [eq,R.edge b q h₂,← h₄,paint_cast]
  exact h.mono hne (L.inj.ne h₁) (eq.symm ▸ R.inj.ne h₂)
    (he.trans h₅.symm) (he.trans h₆.symm)

lemma cell_spec {j : D} {r : P × P} {w n : ℕ} {b₀ : Bool}
    (h : Good c) (hm : Realizes L R m) (hw : Seen L R r j w)
    (hn : fitsEntry b₀ w n) (k l : K) :
    (cell t u m j (ringPos t r.1 j k) (ringPos u r.2 j l) k l).testBit n = true := by
  obtain ⟨he,hc⟩ := hw k l
  have hf := hn.2.2.2 k l
  unfold cell
  simp only [show ((ringPos t r.1 j k,ringPos u r.2 j l) ∈ m) =
    (pixel w k l = 3) from propext ((hm _ _).trans he.symm)]
  split
  · rename_i he'
    rwa [he'] at hf
  rename_i hne
  obtain ⟨z,hz⟩ : ∃ z : D, z.castSucc = pixel w k l :=
    (show ∀ d : C, d ≠ 3 → ∃ z : D, z.castSucc = d by decide) _ hne
  have hs : shade j (pixel w k l) = project j z := by
    rw [← hz]; unfold shade; congr 1
    exact Fin.ext (Nat.mod_eq_of_lt z.isLt)
  have ho := hc hne
  rw [hs] at ho
  apply (Bits.join_spec _ _ _).mpr
  refine ⟨z,by fin_cases z <;> decide,?_⟩
  rw [if_pos (okay_of_color h hm (fun e => hne (he.mpr e)) ho),hz]
  exact hf

lemma choices_spec {j : D} {r : P × P} {w n : ℕ} {b₀ : Bool}
    (h : Good c) (hm : Realizes L R m) (hw : Seen L R r j w) (hn : fitsEntry b₀ w n) :
    n ∈ choices t u m r j := by
  have hb : n < Bits.width := Nat.lt_of_lt_of_le hn.1 (by decide)
  have hx : (choicesMask t u m r j).testBit n = true :=
    (Bits.meet_spec _ _ hb).mpr fun k _ => (Bits.meet_spec _ _ hb).mpr
      fun l _ => cell_spec h hm hw hn k l
  exact (Nat.zero_add n) ▸ select_mem (k:=10) hn.1 hx 0

end Early.Ramsey.FKR.Code
