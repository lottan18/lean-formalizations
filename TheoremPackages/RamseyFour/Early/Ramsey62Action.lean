import Early.Ramsey62Mask

/-! Relabelings of the two critical colorings. A hexadecimal digit gives the
image of a position. We only need soundness of the listed symmetries. -/

namespace Early.Ramsey.FKR

abbrev Hue := Fin 6
abbrev Turn := Fin 10

def tone (e : Hue) (j : D) : D :=
  let n := 0x192261624
  ⟨((n : ℕ) >>> (6*e.val+2*j.val)) % 4 % 3,Nat.mod_lt _ (by decide)⟩

def colorMap (t : Bool) (i : Hue) : P → P :=
  fun x => ⟨(((if t then 0x6125d9aebcf83740428ec93617dbaf502c5b43ad681f9e70d6c7139bf4e5a8201d486a3fe2b795c0fedcba9876543210 else 0xead92615bf8c73409d15ae26fb73c840df9b5713eca8642075fd139bce46a820abef98dc67235410fedcba9876543210 : ℕ) >>> (64*i.val+4*x.val)) % 16),Nat.mod_lt _ (by decide)⟩
def originMap (t : Bool) (i : P) : P → P :=
  fun x => ⟨(((if t then 0x8b3d56e19a2c47f2a91c47f3b80d56e19a2f74c08b3e65d3b80e65d2a91f74c4cf7912a5de6803b6ed5803b7fc4912a5de6b3084cf7a2197fc4a2196ed5b30889abcdef01234567ab89dcfe2301547698baefcd10326745ba98fedc32107654cdef89ab45670123efcd98ba67451032dcfeab8954762301fedcba9876543210 else 0x5a87c31e4b96d20f4b96d20f5a87c31e59e20cb7f348a61d48f31da6e259b70c4e930ad7825fc61b5f821bc6934ed70a5de6b3084cf7a2194cf7a2195de6b308fecdab980132546798badcfe10325476dcef89ba23107645ba98fedc32107654ba89efdc45761023dcfe98ba5476103298abcdfe67543201fedcba9876543210 : ℕ) >>> (64*i.val+4*x.val)) % 16),Nat.mod_lt _ (by decide)⟩
def turnMap (t : Bool) (i : Turn) : P → P :=
  fun x => ⟨(((if t then 0xc47f2a91d56e3b80fedcba9876543210c47f2a91d56e3b80fedcba9876543210c47f2a91d56e3b80fedcba9876543210c47f2a91d56e3b80fedcba9876543210c47f2a91d56e3b80fedcba9876543210 else 0xa5783ce1b4692df01e3c785ab496d2f0843fd16a2e957bc0a6d13f482e59b7c0f528b16c39e47da0c6b1285f394ed7a0c47f2a91d56e3b80192a7f4cd5e6b38089badcef76452310fedcba9876543210 : ℕ) >>> (64*i.val+4*x.val)) % 16),Nat.mod_lt _ (by decide)⟩

def Action (t : Bool) (π : D → D) (f : P → P) : Prop :=
  (∀ j k, π j = π k → j = k) ∧
  (∀ x y, f x = f y → x = y) ∧
  ∀ x y, x ≠ y → table t (f x) (f y) = π (table t x y)

instance (t : Bool) (π : D → D) (f : P → P) : Decidable (Action t π f) := by
  unfold Action
  infer_instance

lemma Action.comp {t : Bool} {π ρ : D → D} {f g : P → P}
    (a : Action t π f) (b : Action t ρ g) : Action t (π ∘ ρ) (f ∘ g) := by
  refine ⟨fun j k h => b.1 _ _ (a.1 _ _ h), fun x y h => b.2.1 _ _ (a.2.1 _ _ h), ?_⟩
  intro x y h
  rw [Function.comp_apply,Function.comp_apply,
    a.2.2 _ _ (fun e => h (b.2.1 _ _ e)), b.2.2 _ _ h]
  rfl

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

lemma colorMap_ok (t : Bool) (e : Hue) :
    Action t (tone e) (colorMap t e) ∧ colorMap t e 0 = 0 := by
  revert t e
  decide +kernel

lemma originMap_ok (t : Bool) (x : P) :
    Action t id (originMap t x) ∧ originMap t x 0 = x := by
  revert t x
  decide +kernel

lemma turnMap_ok (t : Bool) (k : Turn) :
    Action t id (turnMap t k) ∧ turnMap t k 0 = 0 := by
  revert t k
  decide +kernel

def move (t : Bool) (e : Hue) (x : P) : P → P := originMap t x ∘ colorMap t e

lemma move_ok (t : Bool) (e : Hue) (x : P) :
    Action t (tone e) (move t e x) ∧ move t e x 0 = x :=
  ⟨(originMap_ok t x).1.comp (colorMap_ok t e).1,by
    rw [move,Function.comp_apply,(colorMap_ok _ _).2,(originMap_ok _ _).2]⟩

def act (t : Bool) (e : Hue) (x : P) (r : Turn) : P → P :=
  move t e x ∘ turnMap t r

lemma act_ok (t : Bool) (e : Hue) (x : P) (r : Turn) :
    Action t (tone e) (act t e x r) :=
  (move_ok t e x).1.comp (turnMap_ok t r).1

lemma tone_complete (π : D → D) (h : Function.Injective π) : ∃ e, π = tone e := by
  have ht : ∀ a b c : D, a ≠ b → a ≠ c → b ≠ c →
      ∃ e, a = tone e 0 ∧ b = tone e 1 ∧ c = tone e 2 := by decide +kernel
  obtain ⟨e,h₀,h₁,h₂⟩ := ht (π 0) (π 1) (π 2) (h.ne (by decide))
    (h.ne (by decide)) (h.ne (by decide))
  exact ⟨e,by funext j; fin_cases j <;> assumption⟩

end Early.Ramsey.FKR
