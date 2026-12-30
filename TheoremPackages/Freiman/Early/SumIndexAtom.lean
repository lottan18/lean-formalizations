import Early.SumFreiman

/-! # The second isoperimetric number

For the integer equality case in §3 of arXiv:2307.06874 we follow
Hamidoune and Plagne, *A generalization of Freiman's 3k−3 Theorem*,
Acta Arith. 103 (2002), and the arguments for atoms and Sidon sets in
Hamidoune, Serra and Zémor, arXiv:math/0603478, §§3–5.
We allow a subgroup of the ambient finite abelian group as universe. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Index
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {U S X Y : Finset G}

structure GroupSet (U : Finset G) : Prop where
  zero : 0 ∈ U
  add : ∀ {a b}, a ∈ U → b ∈ U → a+b ∈ U
  neg : ∀ {a}, a ∈ U → -a ∈ U

def GroupSet.group (h : GroupSet U) : AddSubgroup G :=
  ⟨⟨⟨↑U,h.add⟩,h.zero⟩,h.neg⟩

theorem GroupSet.sum (h : GroupSet U) (hx : X ⊆ U) (hy : Y ⊆ U) : X+Y ⊆ U := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  exact h.add (hx ha) (hy hb)

theorem right_in_sum (h0 : (0:G) ∈ S) (X : Finset G) : X ⊆ S+X :=
  fun _ hy => mem_add.mpr ⟨_,h0,_,hy,zero_add _⟩

structure Admissible (U S X : Finset G) : Prop where
  sub : X ⊆ U
  size : 2 ≤ X.card
  space : (S+X).card+2 ≤ U.card

structure Atom (U S X : Finset G) : Prop extends Admissible U S X where
  growth : ∀ {Y}, Admissible U S Y → (S+X).card + Y.card ≤ (S+Y).card + X.card
  least : ∀ {Y}, Admissible U S Y → (S+Y).card + X.card ≤ (S+X).card + Y.card →
    X.card ≤ Y.card

theorem Atom.shift (hx : Atom U S X) (h : GroupSet U) {d : G} (hd : d ∈ U) :
    Atom U S ({d}+X) := by
  have hs : (S+({d}+X)).card = (S+X).card := by
    rw [← add_assoc,add_comm S,add_assoc,card_singleton_add]
  refine ⟨⟨h.sum (singleton_subset_iff.mpr hd) hx.sub,?_,?_⟩,?_,?_⟩
  · rw [card_singleton_add]; exact hx.size
  · rw [hs]; exact hx.space
  · intro Y hy
    rw [hs,card_singleton_add]
    exact hx.growth hy
  intro Y hy
  rw [hs,card_singleton_add]
  exact hx.least hy

theorem atom (h : GroupSet U) (h0 : 0 ∈ S) (hy : Admissible U S Y) :
    ∃ X, Atom U S X ∧ 0 ∈ X := by
  classical
  let T := U.powerset.filter (Admissible U S)
  have ht (Z) : Z ∈ T ↔ Admissible U S Z := by
    unfold T
    rw [mem_filter,mem_powerset]
    exact ⟨And.right, fun a => ⟨a.sub,a⟩⟩
  let f := fun Z : Finset G => (S+Z).card - Z.card
  obtain ⟨Z,hz,hf⟩ := exists_min_image T f ⟨Y,(ht Y).mpr hy⟩
  obtain ⟨X,hx,hc⟩ := exists_min_image (T.filter fun W => f W = f Z)
    card ⟨Z,mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨hm,he⟩ := mem_filter.mp hx
  have hX := (ht X).mp hm
  have ha : Atom U S X := by
    refine ⟨hX,?_,?_⟩
    · intro W hw
      have hfw := hf W ((ht W).mpr hw)
      have := card_le_card (right_in_sum h0 W)
      unfold f at he hfw
      omega
    intro W hw hw'
    apply hc W (mem_filter.mpr ⟨(ht W).mpr hw,?_⟩)
    have hfw := hf W ((ht W).mpr hw)
    unfold f at he hfw ⊢
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card from lt_of_lt_of_le (by decide) hX.size)
  exact ⟨_,ha.shift h (h.neg (hX.sub hx)),mem_add.mpr
    ⟨_,mem_singleton_self _,_,hx,neg_add_cancel _⟩⟩

theorem Atom.room (hx : Atom U S X) (h : GroupSet U) (hs : S ⊆ U) :
    (S+X).card + X.card ≤ U.card := by
  let Y := -(U \ (S+X))
  have hy : Y ⊆ U := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_neg.mp hy
    exact h.neg (mem_sdiff.mp hx).1
  have hY : S+Y ⊆ U \ (-X) := by
    intro y hy'
    refine mem_sdiff.mpr ⟨h.sum hs hy hy',?_⟩
    obtain ⟨s,hS,t,ht,rfl⟩ := mem_add.mp hy'
    obtain ⟨u,hu,rfl⟩ := mem_neg.mp ht
    intro ha
    obtain ⟨x,hx,he⟩ := mem_neg.mp ha
    apply (mem_sdiff.mp hu).2
    refine mem_add.mpr ⟨s,hS,x,hx,?_⟩
    calc
      s+x = s - (-x) := by abel
      _ = u := by rw [he]; abel
  have hj : -X ⊆ U := by
    intro x h'
    obtain ⟨x,hyx,rfl⟩ := mem_neg.mp h'
    exact h.neg (hx.sub hyx)
  have hc : Y.card + (S+X).card = U.card := by
    unfold Y
    rw [card_neg,card_sdiff_add_card_eq_card (h.sum hs hx.sub)]
  have hd := card_sdiff_add_card_eq_card hj
  rw [card_neg] at hd
  have := card_le_card hY
  have := hx.size
  have := hx.space
  have := hx.least (Y:=Y) ⟨hy,by omega,by omega⟩ (by omega)
  omega

theorem Atom.inter (hx : Atom U S X) (h : GroupSet U) (hs : S ⊆ U) {d : G}
    (hd : d ∈ U) (hi : 2 ≤ (X ∩ ({d}+X)).card) : X = {d}+X := by
  let Y : Finset G := {d}+X
  have hy := hx.shift h hd
  have he : Y.card = X.card := card_singleton_add _ _
  have hf : (S+Y).card = (S+X).card := by
    unfold Y
    rw [← add_assoc,add_comm S,add_assoc,card_singleton_add]
  change 2 ≤ (X ∩ Y).card at hi
  have h₁ : S+(X ∩ Y) ⊆ S+X := add_subset_add Subset.rfl inter_subset_left
  have h₂ : S+(X ∩ Y) ⊆ S+Y := add_subset_add Subset.rfl inter_subset_right
  have hi' : Admissible U S (X ∩ Y) :=
    ⟨inter_subset_left.trans hx.sub,hi,
      (Nat.add_le_add_right (card_le_card h₁) _).trans hx.space⟩
  have hh := card_le_card (subset_inter h₁ h₂)
  have hu := card_union_add_card_inter X Y
  have hv := card_union_add_card_inter (S+X) (S+Y)
  rw [← add_union] at hv
  have := hx.room h hs
  have := hx.growth hi'
  have := card_le_card (show X ∩ Y ⊆ X ∪ Y from
    inter_subset_left.trans subset_union_left)
  have := hx.growth (Y:=X ∪ Y) ⟨union_subset hx.sub hy.sub,by omega,by omega⟩
  have := hx.least hi' (by omega)
  have hsub : X ⊆ Y := by
    have hxy : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact hxy ▸ (show X ∩ Y ⊆ Y from inter_subset_right)
  exact eq_of_subset_of_card_le hsub he.le

end Early.SumProduct.Index
end
