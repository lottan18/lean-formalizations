import Early.Ramsey62K15
import Early.Ramsey62K16
import Early.Ramsey62Chart

/-! A color neighborhood of size 15 or 16 embeds in a critical template.
For size 15, first add one vertex using the deficient colors. -/
open Finset
namespace Early.Ramsey.FKR

lemma local_class {α : Type} [Fintype α] {c : α → α → D} (hc : Good c)
    (h : Fintype.card α = 15 ∨ Fintype.card α = 16) : Represented c := by
  have transport : ∀ {n : ℕ} (e : α ≃ Fin n), Good (fun a b => c (e.symm a) (e.symm b)) := by
    intro n e
    exact ⟨fun _ _ => hc.symm _ _, fun h₁ h₂ h₃ =>
      hc.mono (e.symm.injective.ne h₁) (e.symm.injective.ne h₂) (e.symm.injective.ne h₃)⟩
  rcases h with h|h
  · let e := Fintype.equivFinOfCardEq h
    obtain ⟨d,hd,he⟩ := k15 (transport e)
    obtain ⟨t,f,p,hf⟩ := k16 hd
    let g : α ↪ P := ⟨fun x => (e x).castSucc,fun _ _ he =>
      e.injective (Fin.castSucc_injective _ he)⟩
    refine ⟨t,g.trans f,p,?_⟩
    intro x y hxy
    have hv := hf (g x) (g y) (g.injective.ne hxy)
    change d (e x).castSucc (e y).castSucc = _ at hv
    rw [he,e.symm_apply_apply,e.symm_apply_apply] at hv
    exact hv
  let e := Fintype.equivFinOfCardEq h
  obtain ⟨t,f,p,hf⟩ := k16 (transport e)
  refine ⟨t,e.toEmbedding.trans f,p,?_⟩
  intro x y hxy
  have hv := hf (e x) (e y) (e.injective.ne hxy)
  simp only [e.symm_apply_apply] at hv
  exact hv

theorem catalog {c : Host} (h : Good c) : Catalog c := by
  classical
  intro i x hx
  let φ : D ↪ C := ⟨i.succAbove,Fin.succAbove_right_injective⟩
  have hm : ∀ j, φ j ≠ i := i.succAbove_ne
  let g : C → D := fun a => if ha : a ≠ i then (palette_onto hm ha).choose else 0
  have hg (a : C) (ha : a ≠ i) : φ (g a) = a := by
    simp only [g,dif_pos ha]
    exact (palette_onto hm ha).choose_spec
  let d : ↥(N c i x) → ↥(N c i x) → D := fun y z => g (c y z)
  have back (y z : N c i x) (hyz : y ≠ z) : φ (d y z) = c y z :=
    hg _ (h.avoid y.property z.property fun e => hyz (Subtype.ext e))
  have hd : Good d := by
    constructor
    · intro y z
      exact congrArg g (h.symm y z)
    intro y z w hyz hyw hzw e e'
    apply h.mono (x:=y.val) (y:=z.val) (z:=w.val) (fun he => hyz (Subtype.ext he))
      (fun he => hyw (Subtype.ext he)) (fun he => hzw (Subtype.ext he))
    · rw [←back y z hyz,←back y w hyw,e]
    · rw [←back y z hyz,←back z w hzw,e']
  have size : Fintype.card ↥(N c i x) = 15 ∨ Fintype.card ↥(N c i x) = 16 := by
    rw [Fintype.card_coe]
    have hu := h.deg_le i x
    unfold deg at hx hu
    omega
  obtain ⟨t,f,p,hf⟩ := local_class hd size
  refine ⟨t,f,p.toEmbedding.trans φ,fun j => hm (p j),?_⟩
  intro y z hyz
  rw [←back y z hyz,hf y z hyz]
  rfl

end Early.Ramsey.FKR
