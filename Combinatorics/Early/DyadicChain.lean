import Early.DyadicBlocks

/-! Follow the denser half down the binary tree and use the finite
pigeonhole argument (Kőnig's lemma) to obtain a coherent sequence. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace Early.Differences
variable (X : ℕ → Prop)

def parent (j : ℕ) (s : Block X (j+1)) := (half X j s).choose

def down {i j : ℕ} (h : i ≤ j) : Block X j → Block X i :=
  Nat.leRecOn (C:=fun t => Block X t → Block X i) h
    (fun {k} f => f ∘ parent X k) id

@[simp] theorem down_zero (i : ℕ) (s : Block X i) : down X (le_refl i) s = s := by
  rw [down,Nat.leRecOn_self]; rfl

theorem down_next {i j : ℕ} (h : i ≤ j) (s : Block X (j+1)) :
    down X (Nat.le_succ_of_le h) s = down X h (parent X j s) := by
  unfold down
  rw [Nat.leRecOn_succ h]
  rfl

theorem down_trans {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) (s : Block X k) :
    down X h (down X g s) = down X (h.trans g) s := by
  induction g with
  | refl => rw [down_zero]
  | @step k hk ih => rw [down_next X hk,down_next X (h.trans hk),ih]

theorem chain_exists :
    ∃ (S : ℕ → Finset ℕ) (L : ℕ → ℕ), (∀ j, L j ≤ 2^j) ∧
      (∀ j, S j ⊆ range (2^j) ∧ Free X (S j) ∧ density X * (↑(2^j:ℕ):ℝ) ≤ (S j).card) ∧
      ∀ j, ∃ b, L (j+1) = L j + b ∧ ∀ x ∈ S j, x+b ∈ S (j+1) := by
  obtain ⟨f,hf⟩ := exists_seq_forall_proj_of_forall_finite (α:=Block X)
    (fun {_ _} h => down X h) (fun {_} => down_zero X _) (fun {_ _ _} => down_trans X)
      (fun _ _ => Set.toFinite _)
  have he (j : ℕ) : ∃ b ≤ 2^j, ∀ x ∈ (f j).val, x+b ∈ (f (j+1)).val := by
    have hj : parent X j (f (j+1)) = f j := by
      simpa only [down_next X (le_refl j),down_zero] using hf (Nat.le_succ j)
    rw [← hj]
    exact (half X j (f (j+1))).choose_spec
  choose b hb hx using he
  let L := fun j => ∑ i ∈ range j, b i
  have hL (j : ℕ) : L (j+1) = L j + b j := sum_range_succ _ _
  refine ⟨fun j => (f j).val,L,?_,fun j => spec_block X (f j),fun j => ⟨b j,hL j,hx j⟩⟩
  intro j
  induction j with
  | zero => simp [L]
  | succ j ih => rw [hL,pow_succ,Nat.mul_two]; exact Nat.add_le_add ih (hb j)

/-- The right and reflected left parts, each translated to start at 0. -/
def right (s : Finset ℕ) (l : ℕ) :=
  (s.filter fun a => l ≤ a).image fun a => a-l
def left (s : Finset ℕ) (l : ℕ) :=
  (s.filter fun a => ¬l ≤ a).image fun a => l-1-a

lemma sides_card (s : Finset ℕ) (l : ℕ) : (right s l).card + (left s l).card = s.card := by
  unfold right left
  rw [card_image_of_injOn,card_image_of_injOn,card_filter_add_card_filter_not]
  all_goals
    intro a ha b hb he
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    dsimp at he
    omega

lemma sides_range {s : Finset ℕ} {l n : ℕ} (h : s ⊆ range n) :
    right s l ⊆ range (n-l) ∧ left s l ⊆ range l := by
  constructor <;> intro x hx <;> obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  all_goals
    have hu := mem_range.mp (h (mem_filter.mp ha).1)
    have := (mem_filter.mp ha).2
    apply mem_range.mpr
    omega

lemma sides_free {s : Finset ℕ} {l : ℕ} (h : Free X s) :
    Free X (right s l) ∧ Free X (left s l) := by
  constructor <;> intro x hx y hy hxy <;> obtain ⟨a,ha,rfl⟩ := mem_image.mp hx <;>
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy <;>
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha <;> obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  · rw [show a-l-(b-l) = a-b by omega]
    exact h a ha b hb (by omega)
  · rw [show (l-1-a)-(l-1-b) = b-a by omega]
    exact h b hb a ha (by omega)

lemma sides_grow {s t : Finset ℕ} {l b : ℕ} (h : ∀ x ∈ s, x+b ∈ t) :
    right s l ⊆ right t (l+b) ∧ left s l ⊆ left t (l+b) := by
  constructor <;> intro x hx <;> obtain ⟨a,ha,rfl⟩ := mem_image.mp hx <;>
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha <;>
    exact mem_image.mpr ⟨a+b,mem_filter.mpr ⟨h a ha,by omega⟩,by omega⟩

end Early.Differences
