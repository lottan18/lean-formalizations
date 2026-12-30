import Early.Ramsey62Chart

/-! A cycle order for the five neighbors of every position in every color.
Use the smaller of the remaining colors along the pentagon. -/

open Finset
namespace Early.Ramsey.FKR

def project (j : D) (k : D) : C :=
  if k = 0 then 3 else if k = 1 then (if j = 0 then 1 else 0)
  else if j = 2 then 1 else 2

def ringPos (t : Bool) (x : P) (j : D) (k : K) : P :=
  let data := if t then
    0xa6982dc4b175e30ab780cd593f4621b4893fe6a057c21ba591ef782d6430e6cd2f5980a7431fe4c3d7891b5620f7dc0e4ba256831ef5d1c6ab374920e2391c45a0dfb86f3b10d5482ce9a7c3280e67b1fda94a2d10f7693ec8b5d76a584e10cfb92b7f54c6910eda83c6784a5f32de9b0e6954d7b32fc8a1
    else 0xba691dc48275e30ab780cd59364f21b4893fe6a0c7521a5982ef7b1d6430ef5d2c6980a7431fe4c3d7891b6520f7dc0e4ba265831e6cd1f5ab374920e2391c45a0df8b6f3280d54b1ce9a7c3b10e6782fda94a2d10f7693ecb85d76a584e10fcb92c67b4f5910eda8387f54a6c32de9b0e6954d7b32cf8a1
  ⟨((data : ℕ) >>> (60*x.val+20*j.val+4*k.val)) % 16, Nat.mod_lt _ (by decide)⟩

lemma project_avoids (j k : D) : project j k ≠ j.castSucc := by revert j k; decide
lemma project_inj (j : D) : Function.Injective (project j) := by
  revert j
  unfold Function.Injective
  decide

set_option maxHeartbeats 1000000
lemma ringPos_mem (t : Bool) (x : P) (j : D) (k : K) :
    ringPos t x j k ∈ line t x j := by
  rw [mem_line]
  revert t x j k
  decide +kernel

lemma ringPos_inj (t : Bool) (x : P) (j : D) : Function.Injective (ringPos t x j) := by
  revert t x j
  unfold Function.Injective
  decide +kernel

lemma ringPos_edges (t : Bool) (x : P) (j : D) (k l : K) (h : k ≠ l) :
    (table t (ringPos t x j k) (ringPos t x j l)).castSucc = project j (edge5 k l) := by
  revert t x j k l
  decide +kernel

lemma ringPos_range (t : Bool) (x : P) (j : D) :
    (univ.image (ringPos t x j)) = (line t x j).toFinset := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    exact List.mem_toFinset.mpr (ringPos_mem t x j k)
  rw [line_card,card_image_of_injective _ (ringPos_inj _ _ _),card_univ,Fintype.card_fin]

def paint (i : C) (φ : D ↪ C) (k : C) : C :=
  if k = 3 then i else φ ⟨k.val%3,Nat.mod_lt _ (by decide)⟩

@[simp] lemma paint_cast (i : C) (φ : D ↪ C) (j : D) : paint i φ j.castSucc = φ j := by
  have ht : j.castSucc ≠ (3:C) := by revert j; decide
  unfold paint
  rw [if_neg ht]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt j.isLt)

lemma paint_inj {i : C} {φ : D ↪ C} (hφ : ∀ j, φ j ≠ i) : Function.Injective (paint i φ) := by
  intro x y h
  unfold paint at h
  split at h <;> split at h
  · rename_i hx hy; exact hx.trans hy.symm
  · exact False.elim (hφ _ h.symm)
  · exact False.elim (hφ _ h)
  · rename_i hx hy
    have he : ∀ u v : C, u ≠ 3 → v ≠ 3 → u.val%3 = v.val%3 → u = v := by decide
    exact he x y hx hy (congrArg Fin.val (φ.injective h))

def ringPal {i : C} {φ : D ↪ C} (hφ : ∀ j, φ j ≠ i) (j : D) : D ↪ C :=
  ⟨paint i φ ∘ project j,(paint_inj hφ).comp (project_inj j)⟩

lemma ringPal_avoids {i : C} {φ : D ↪ C} (hφ : ∀ j, φ j ≠ i) (j k : D) :
    ringPal hφ j k ≠ φ j := by
  rw [← paint_cast i φ j]
  exact (paint_inj hφ).ne (project_avoids _ _)

end Early.Ramsey.FKR
