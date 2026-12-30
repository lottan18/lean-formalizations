import Early.Ramsey15Layout
import Early.Ramsey15Obstruction

/-! The extension step from fifteen to sixteen vertices.
At each old vertex use its deficient color for the new edge. -/
open Finset
namespace Early.Ramsey.FKR.Fifteen

theorem not_joint {c : Graph} (hc : Good c) {x y : W} {r : D}
    (hx : (star c x r).card = 4) (hy : (star c y r).card = 4) (hxy : x ≠ y) :
    c x y ≠ r := by
  intro e
  have em := mem_star.mpr ⟨hxy,e⟩
  obtain ⟨b,g,hrb,hrg,hbg,mb,mg⟩ := split_marks hc em hy
  obtain ⟨f,hf⟩ := initial_row em hx
  obtain ⟨s,hs⟩ := pentagon hc hrb hrg hbg (other_five hc hx hrb) mb (by decide)
  obtain ⟨t,ht⟩ := pentagon hc hrg hrb hbg.symm (other_five hc hx hrg) mg (by decide)
  obtain ⟨p,hp⟩ := build hc hrb hrg hbg hf hs ht
  exact no_fixed hp

def enlarge (c : Graph) (r : W → D) : P → P → D :=
  Fin.lastCases (Fin.lastCases (0 : D) r) fun i =>
    Fin.lastCases (r i) (c i)

variable {c : Graph} {r : W → D}

@[simp] lemma old (x y : W) : enlarge c r x.castSucc y.castSucc = c x y := by
  simp only [enlarge,Fin.lastCases_castSucc]

@[simp] lemma new (x : W) : enlarge c r x.castSucc (Fin.last 15) = r x := by
  simp only [enlarge,Fin.lastCases_castSucc,Fin.lastCases_last]

@[simp] lemma new' (x : W) : enlarge c r (Fin.last 15) x.castSucc = r x := by
  simp only [enlarge,Fin.lastCases_castSucc,Fin.lastCases_last]

lemma extend (hc : Good c) (hr : ∀ x, (star c x (r x)).card = 4) : Good (enlarge c r) := by
  have pair (x y : W) (h : x.castSucc ≠ y.castSucc) (e : r x = r y) : c x y ≠ r x :=
    not_joint hc (hr x) (by rw [e]; exact hr y) (fun eq => h (congrArg Fin.castSucc eq))
  constructor
  · intro x y
    cases x using Fin.lastCases <;> cases y using Fin.lastCases <;> simp only [old,new,new',hc.symm]
  · intro x y z hxy hxz hyz h1 h2
    cases x using Fin.lastCases <;> cases y using Fin.lastCases <;> cases z using Fin.lastCases <;>
      simp only [old,new,new'] at h1 h2
    · exact hxy rfl
    · exact hxy rfl
    · exact hxz rfl
    · exact pair _ _ hyz h1 h2.symm
    · exact hyz rfl
    · exact pair _ _ hxz h2 h1.symm
    · exact pair _ _ hxy (h1.symm.trans h2) h1
    · exact hc.mono (fun e => hxy (congrArg Fin.castSucc e))
        (fun e => hxz (congrArg Fin.castSucc e)) (fun e => hyz (congrArg Fin.castSucc e)) h1 h2

end Early.Ramsey.FKR.Fifteen

namespace Early.Ramsey.FKR
open Fifteen

theorem k15 {c : Fin 15 → Fin 15 → D} (h : Good c) :
    ∃ d : P → P → D, Good d ∧ ∀ x y : Fin 15, d x.castSucc y.castSucc = c x y := by
  choose r hr using deficient h
  exact ⟨enlarge c r,extend h hr,fun _ _ => old _ _⟩

end Early.Ramsey.FKR
