import Early.SumFanRows

/-! The last step of the fan argument. A triple whose middle is the
sum of its neighbors must occur at an end. After reversal if needed,
the other rays then form a descending progression of step a₀.
If every middle is the average, the rays form a single progression. -/

open Finset
noncomputable section
namespace Early.SumProduct.Fan.Rows

private structure ChainFacts (B : Finset ℝ) (n : ℕ) (a : ℕ → ℝ) (m : ℕ → ℕ) : Prop where
  hn : 1 ≤ n
  hp : ∀ i ≤ n, 0 < a i
  hm : ∀ i ≤ n, 0 < m i
  hne : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → a i ≠ a j
  hmem : ∀ x : ℝ, x ∈ B ↔ ∃ i ≤ n, x ∈ seg (a i) (a i) (m i)
  hmid : ∀ i, 0 < i → i < n → m i = 1
  hends : n ≤ 2 → m 0 = 1 ∨ m n = 1
  htr : ∀ i, i+2 ≤ n → a i + a (i+2) = a (i+1) ∨
    (a i + a (i+2) = 2*a (i+1) ∧ m i = 1 ∧ m (i+2) = 1)
  hdisj : ∀ i ≤ n, ∀ j ≤ n, i ≠ j →
    Disjoint (seg (a i) (a i) (m i)) (seg (a j) (a j) (m j))

namespace ChainFacts
variable {n : ℕ} {B : Finset ℝ} {a : ℕ → ℝ} {m : ℕ → ℕ}

private lemma reverse (h : ChainFacts B n a m) :
    ChainFacts B n (fun i => a (n-i)) (fun i => m (n-i)) := by
  refine ⟨h.hn,fun i _ => h.hp _ (Nat.sub_le _ _),fun i _ => h.hm _ (Nat.sub_le _ _),
    fun i hi j hj hne => h.hne _ (Nat.sub_le _ _) _ (Nat.sub_le _ _) (by omega),
    ?_,fun i hi hi' => h.hmid _ (by omega) (by omega),?_,?_,
    fun i hi j hj hne => h.hdisj _ (Nat.sub_le _ _) _ (Nat.sub_le _ _) (by omega)⟩
  · intro x
    rw [h.hmem]
    constructor
    · rintro ⟨i,hi,hx⟩
      exact ⟨n-i,Nat.sub_le _ _,by simpa only [Nat.sub_sub_self hi] using hx⟩
    rintro ⟨i,_,hx⟩
    exact ⟨n-i,Nat.sub_le _ _,hx⟩
  · intro hn
    simpa using (h.hends hn).symm
  intro i hi
  have ht := h.htr (n-(i+2)) (by omega)
  rw [show n-(i+2)+2=n-i by omega,show n-(i+2)+1=n-(i+1) by omega,add_comm] at ht
  exact ht.imp_right fun ht => ⟨by linarith [ht.1],ht.2.2,ht.2.1⟩

private lemma mem_first (x d : ℝ) (l : ℕ) :
    x ∈ seg 0 d (l+1) ↔ x = 0 ∨ x ∈ seg d d l := by
  simp only [seg,mem_image,mem_range,zero_add]
  constructor
  · rintro ⟨i,hi,rfl⟩
    cases i with
    | zero => exact Or.inl (by simp)
    | succ i =>
      exact Or.inr ⟨i,by omega,by rw [Nat.cast_succ]; ring⟩
  rintro (rfl | ⟨i,hi,rfl⟩)
  · exact ⟨0,by omega,by simp⟩
  exact ⟨i+1,by omega,by rw [Nat.cast_succ]; ring⟩

private lemma seg_single (x y d : ℝ) : x ∈ seg y d 1 ↔ x = y := by
  simp [seg]

private lemma descending_step (h : ChainFacts B n a m)
  (hf : 2 ≤ n → a 0 + a 2 = a 1) (i : ℕ) (hi : 0 < i) (hi' : i < n) : a i = a (i+1) + a 0 := by
  have hp := h.hp 0 (Nat.zero_le _)
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hz : i = 0
    · subst i; linarith [hf (by omega)]
    have hprev := ih (by omega) (by omega)
    rcases h.htr i (by omega) with he|⟨he,_⟩
    · linarith [h.hp (i+2) (by omega)]
    linarith

/-- For n=1 the second progression is a singleton. -/
private lemma descending (h : ChainFacts B n a m) (hend : m n = 1)
    (hf : 2 ≤ n → a 0 + a 2 = a 1) : TwoAP (insert 0 B) := by
  have hn := h.hn
  have hp := h.hp 0 (by omega)
  have hs (i : ℕ) (hi : 0 < i) (hi' : i ≤ n) : m i = 1 := by
    rcases eq_or_lt_of_le hi' with rfl | hlt
    · exact hend
    exact h.hmid i hi hlt
  have step := h.descending_step hf
  have hex (k : ℕ) (hk : k < n) : a (n-k) = a n + k*a 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [step (n-(k+1)) (by omega) (by omega),show n-(k+1)+1=n-k by omega,
        ih (by omega),Nat.cast_succ]
      ring
  have ht (x : ℝ) : x ∈ seg (a n) (a 0) n ↔ ∃ i, 0 < i ∧ i ≤ n ∧ x = a i := by
    constructor
    · intro hx
      obtain ⟨k,hk,he⟩ := mem_image.mp hx
      have hk' := mem_range.mp hk
      exact ⟨n-k,by omega,by omega,he.symm.trans (hex k hk').symm⟩
    rintro ⟨i,hi,hi',rfl⟩
    exact mem_image.mpr ⟨n-i,mem_range.mpr (by omega),
      by simpa only [Nat.sub_sub_self hi'] using (hex (n-i) (by omega)).symm⟩
  refine ⟨0,a n,a 0,hp,m 0+1,n,by omega,hn,?_,?_⟩
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,hi',rfl⟩ := (ht x).mp hy
    rcases (mem_first _ _ _).mp hx with he|he
    · exact (h.hp i hi').ne' he
    exact disjoint_left.mp (h.hdisj 0 (by omega) i hi' (by omega)) he
      (by rw [hs i hi hi',seg_single])
  ext x
  rw [mem_insert,h.hmem,mem_union,mem_first,ht]
  constructor
  · rintro (hx|⟨i,hi,hx⟩)
    · exact Or.inl (Or.inl hx)
    by_cases hz : i = 0
    · subst i
      exact Or.inl (Or.inr hx)
    rw [hs i (by omega) hi,seg_single] at hx
    exact Or.inr ⟨i,by omega,hi,hx⟩
  rintro ((hx|hx)|⟨i,hi,hi',hx⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨0,by omega,hx⟩
  exact Or.inr ⟨i,hi',by rw [hs i hi hi',seg_single]; exact hx⟩

private lemma linear (h : ChainFacts B n a m) (hinc : a 0 < a 1)
    (hs : ∀ i ≤ n, m i = 1)
    (hd : ∀ i, i+2 ≤ n → a i + a (i+2) = 2*a (i+1)) : TwoAP (insert 0 B) := by
  let d := a 1 - a 0
  have hp : 0 < d := sub_pos.mpr hinc
  have step (i : ℕ) (hi : i < n) : a (i+1) = a i + d := by
    induction i with
    | zero => unfold d; ring
    | succ i ih =>
      have he := hd i (by omega)
      linarith [ih (by omega)]
  have he (i : ℕ) (hi : i ≤ n) : a i = a 0 + i*d := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [step i (by omega),ih (by omega),Nat.cast_succ]
      ring
  have hm (x : ℝ) : x ∈ B ↔ x ∈ seg (a 0) d (n+1) := by
    rw [h.hmem]
    constructor
    · rintro ⟨i,hi,hx⟩
      rw [hs i hi,seg_single] at hx
      exact mem_image.mpr ⟨i,mem_range.mpr (by omega),(he i hi).symm.trans hx.symm⟩
    intro hx
    obtain ⟨i,hi,hx⟩ := mem_image.mp hx
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    exact ⟨i,hi',by rw [hs i hi',seg_single]; exact hx.symm.trans (he i hi').symm⟩
  refine ⟨0,a 0,d,hp,1,n+1,by decide,by omega,?_,?_⟩
  · apply disjoint_left.mpr
    intro x hx hy
    rw [seg_single] at hx
    obtain ⟨i,hi,hu⟩ := (h.hmem x).mp ((hm x).mpr hy)
    rw [hs i hi,seg_single] at hu
    exact (h.hp i hi).ne' (hu.symm.trans hx)
  ext x
  rw [mem_insert,mem_union,seg_single,hm]

/-- Two overlapping triples rule out a peak in the interior.
At a left peak the far endpoint must be a singleton when n > 2. -/
private lemma left (h : ChainFacts B n a m) (hn : 2 ≤ n) (hf : a 0 + a 2 = a 1) :
    TwoAP (insert 0 B) := by
  by_cases he : m n = 1
  · exact h.descending he (fun _ => hf)
  by_cases hsmall : n ≤ 2
  · have h₀ := (h.hends hsmall).resolve_right he
    apply h.reverse.descending (by simpa using h₀)
    intro _
    have heq : n = 2 := by omega
    subst n
    exact (add_comm _ _).trans hf
  have hprev := h.descending_step (fun _ => hf) (n-2) (by omega) (by omega)
  rcases h.htr (n-2) (by omega) with h₁|⟨_,_,h₂⟩
  · linarith [h.hp 0 (by omega), h.hp (n-2+2) (by omega)]
  rw [Nat.sub_add_cancel hn] at h₂
  contradiction

private lemma classify (h : ChainFacts B n a m) : TwoAP (insert 0 B) := by
  have hn := h.hn
  by_cases hs : n = 1
  · rcases h.hends (by omega) with he|he
    · exact h.reverse.descending (by simpa using he) (by omega)
    exact h.descending he (by omega)
  by_cases hpeak : ∃ i, i+2 ≤ n ∧ a i + a (i+2) = a (i+1)
  · obtain ⟨i,hi,hf⟩ := hpeak
    by_cases hl : i = 0
    · subst i
      exact h.left hi hf
    by_cases hr : i+2 = n
    · apply h.reverse.left (by omega)
      rw [Nat.sub_zero,show n-2=i by omega,show n-1=i+1 by omega,← hr,add_comm]
      exact hf
    have h₁ := h.htr (i-1) (by omega)
    rw [show i-1+2=i+1 by omega,show i-1+1=i by omega] at h₁
    have h₂ := h.htr (i+1) (by omega)
    have hp := h.hp (i-1) (by omega)
    have hq := h.hp (i+1+2) (by omega)
    have hm := h.hp i (by omega)
    have hn' := h.hp (i+2) hi
    rcases h₁ with h₁|⟨h₁,_⟩ <;> rcases h₂ with h₂|⟨h₂,_⟩ <;> linarith
  have hd (i) (hi : i+2 ≤ n) :=
    (h.htr i hi).resolve_left (fun he => hpeak ⟨i,hi,he⟩)
  have hm (i) (hi : i ≤ n) : m i = 1 := by
    by_cases hz : i = 0
    · subst i
      exact (hd 0 (by omega)).2.1
    rcases eq_or_lt_of_le hi with rfl|hi'
    · have ht := (hd (i-2) (by omega)).2.2
      rwa [Nat.sub_add_cancel (by omega : 2 ≤ i)] at ht
    exact h.hmid i (by omega) hi'
  rcases lt_or_gt_of_ne (h.hne 0 (by omega) 1 hn (by decide)) with hinc|hdec
  · exact h.linear hinc hm (fun i hi => (hd i hi).1)
  have hstep (i) (hi : i < n) : a (i+1) < a i := by
    induction i with
    | zero => exact hdec
    | succ i ih => linarith [ih (by omega),(hd i (by omega)).1]
  apply h.reverse.linear
  · have hu := hstep (n-1) (by omega)
    rwa [Nat.sub_add_cancel hn] at hu
  · exact fun i _ => hm _ (Nat.sub_le _ _)
  intro i hi
  have he := (hd (n-(i+2)) (by omega)).1
  rw [show n-(i+2)+2=n-i by omega,show n-(i+2)+1=n-(i+1) by omega] at he
  exact (add_comm _ _).trans he

end ChainFacts

/-- Classify the sequence of rays and restore the origin. -/
theorem chain_twoAP {n : ℕ} {B : Finset ℝ} (a : ℕ → ℝ) (m : ℕ → ℕ)
    (hn : 1 ≤ n) (hp : ∀ i ≤ n, 0 < a i) (hm : ∀ i ≤ n, 0 < m i)
    (hne : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → a i ≠ a j)
    (hmem : ∀ x : ℝ, x ∈ B ↔ ∃ i ≤ n, x ∈ seg (a i) (a i) (m i))
    (hmid : ∀ i, 0 < i → i < n → m i = 1)
    (hends : n ≤ 2 → m 0 = 1 ∨ m n = 1)
    (htr : ∀ i, i+2 ≤ n → a i + a (i+2) = a (i+1) ∨
      (a i + a (i+2) = 2*a (i+1) ∧ m i = 1 ∧ m (i+2) = 1))
    (hdisj : ∀ i ≤ n, ∀ j ≤ n, i ≠ j →
      Disjoint (seg (a i) (a i) (m i)) (seg (a j) (a j) (m j))) :
    TwoAP (insert 0 B) :=
  ChainFacts.classify (B:=B) (n:=n) (a:=a) (m:=m)
    ⟨hn,hp,hm,hne,hmem,hmid,hends,htr,hdisj⟩

end Early.SumProduct.Fan.Rows
end
