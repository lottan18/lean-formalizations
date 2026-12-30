import Early.Ramsey62Words

/-! Ordered pentagons through position zero, and their translates. -/
open Finset
namespace Early.Ramsey.FKR.Pairs

def seed (t : Bool) (k : Turn) (i : K) : P :=
  let a : ℕ := if t then 0x3e57075e30346d0d6430265b0b56202947074920b9ed0de9b0
    else 0x3e57075e30346d0d6430256b0b65202947074920b9ed0de9b0
  ⟨(a >>> (4*(k.val*5+i.val))) % 16,Nat.mod_lt _ (by decide)⟩

def E (t : Bool) (x y : P) (d : D) := x ≠ y ∧ table t x y = d
instance (t : Bool) (x y : P) (d : D) : Decidable (E t x y d) := by unfold E; infer_instance

set_option maxHeartbeats 1500000 in
lemma origin : ∀ t : Bool, ∀ a : P, E t 0 a 1 →
    ∀ b : P, E t 0 b 2 → E t a b 1 →
    ∀ c : P, E t 0 c 2 → E t a c 2 → E t b c 1 →
    ∀ d : P, E t 0 d 1 → E t a d 2 → E t b d 2 → E t c d 1 →
    ∃ k : Turn, a = seed t k 1 ∧ b = seed t k 2 ∧ c = seed t k 3 ∧ d = seed t k 4 :=
  by decide +kernel

variable {t : Bool} {p q : K → P}

lemma at_zero (hp : Pent t p) (h : p 0 = 0) : ∃ k, p = seed t k := by
  have e : ∀ i j, i ≠ j → E t (p i) (p j) (edge5 i j) :=
    fun i j hn => ⟨hp.1.ne hn,hp.2 i j hn⟩
  have e0 : ∀ j, 0 ≠ j → E t 0 (p j) (edge5 0 j) := by
    intro j hn
    simpa only [h] using e 0 j hn
  obtain ⟨k,h1,h2,h3,h4⟩ := origin t _ (e0 1 (by decide))
    _ (e0 2 (by decide)) (e 1 2 (by decide))
    _ (e0 3 (by decide)) (e 1 3 (by decide)) (e 2 3 (by decide))
    _ (e0 4 (by decide)) (e 1 4 (by decide)) (e 2 4 (by decide)) (e 3 4 (by decide))
  have h0 : ∀ t k, seed t k 0 = 0 := by decide
  exact ⟨k,by funext i; fin_cases i; exact h.trans (h0 t k).symm; exact h1; exact h2; exact h3; exact h4⟩

lemma reduce (hp : Pent t p) (y : P) :
    ∃ z, Pent t z ∧ p = originMap t y ∘ z := by
  let f := originMap t y
  have a : Action t id f := (originMap_ok t y).1
  have hf : Function.Injective f := fun _ _ e => a.2.1 _ _ e
  have hs := Finite.surjective_of_injective hf
  choose z hz using fun i => hs (p i)
  have hz' : Function.Injective z := by
    intro i j e
    exact hp.1 (((hz i).symm.trans (congrArg f e)).trans (hz j))
  refine ⟨z,⟨hz',?_⟩,funext fun i => (hz i).symm⟩
  intro i j hij
  have eq := a.2.2 _ _ (hz'.ne hij)
  rw [hz,hz,hp.2 i j hij] at eq
  exact eq.symm

lemma through (hp : Pent t p) :
    ∃ k, p = originMap t (p 0) ∘ seed t k := by
  obtain ⟨z,hz,e⟩ := reduce hp (p 0)
  have h : z 0 = 0 := (originMap_ok t (p 0)).1.2.1 _ _
    ((congrFun e 0).symm.trans (originMap_ok t (p 0)).2.symm)
  obtain ⟨k,rfl⟩ := at_zero hz h
  exact ⟨k,e⟩

def overlay (p q : K → P) (i j : K) (t : Bool) : C :=
  if p i = q j then 3 else (table t (p i) (q j)).castSucc

def hits (p q : K → P) :=
  ((([0,1,2,3,4] : List K).map p).filter fun x =>
    (([0,1,2,3,4] : List K).map q).contains x).length

def matchPair (t : Bool) (p q : K → P) (w : ℕ) :=
  (hits p q = 0 ∨ hits p q = 2 ∨ hits p q = 5) ∧
  ∀ i j, pixel w i j = overlay p q i j t

instance (t : Bool) (p q : K → P) (w : ℕ) : Decidable (matchPair t p q w) := by
  unfold matchPair
  infer_instance

end Early.Ramsey.FKR.Pairs
