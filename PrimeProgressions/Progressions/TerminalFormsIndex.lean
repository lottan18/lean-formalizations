import Progressions.TerminalFormsFinite

/-! Index the full moment by an ordinary finite type. A face retains
one representative of a pair of corners differing in its missing bit. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Progressions.Terminal.Forms
open PET Progressions.Dual
variable {ι : Type} {d s j n : ℕ} {u t : Finset ι} {r : ι} {p : ι → Y d}

abbrev Faces (s : ℕ) := Σ γ : Fin s, ↥(corners (univ.erase γ))
abbrev Inner (u t : Finset ι) (s : ℕ) := (V s × ↥(t \ u)) ⊕ Faces s
abbrev Index (u t : Finset ι) (s j : ℕ) := V s ⊕ (Fin j × Inner u t s)

def active (e : Fin s ≃ ↥(u.erase r)) (γ : Fin s) := (e γ).val

variable (e : Fin s ≃ ↥(u.erase r))

theorem active_mem (γ : Fin s) : active e γ ∈ u := (mem_erase.mp (e γ).property).2

theorem active_ne (γ : Fin s) : active e γ ≠ r := (mem_erase.mp (e γ).property).1

theorem active_inj : Function.Injective (active e) :=
  fun _ _ h => e.injective (Subtype.ext h)

def slot : Index u t s j → Slot ι s j
  | .inl v => ⟨r,none,v⟩
  | .inr (b,.inl (v,x)) => ⟨x.val,some b,v⟩
  | .inr (b,.inr ⟨γ,v⟩) => ⟨active e γ,some b,v.val⟩

lemma valid_slot (h : TerminalData u t p r) (x : Index u t s j) :
    Valid t r (active e) (slot e x) := by
  rcases x with v | ⟨b,⟨v,x⟩ | ⟨γ,v⟩⟩
  · exact ⟨h.subset h.root,iff_of_true rfl rfl,
      fun δ he => (active_ne e δ he.symm).elim⟩
  · obtain ⟨ht,hu⟩ := mem_sdiff.mp x.property
    refine ⟨ht,?_,fun δ he => ?_⟩
    · simp [slot,show x.val ≠ r from fun h' => hu (h' ▸ h.root)]
    · change x.val = active e δ at he
      exact (hu (he.symm ▸ active_mem e δ)).elim
  · refine ⟨h.subset (active_mem e γ),?_,fun δ he => ?_⟩
    · simp [slot,active_ne e γ]
    · obtain rfl := active_inj e he
      exact Terminal.mem.mp v.property γ (notMem_erase _ _)

theorem slot_injective : Function.Injective (slot (t:=t) (j:=j) e) := by
  intro x y h
  rcases x with v | ⟨b,x⟩ <;> rcases y with w | ⟨c,y⟩
  · exact congrArg Sum.inl (congrArg Slot.bits h)
  · cases y <;> simp [slot] at h
  · cases x <;> simp [slot] at h
  have hcopy := congrArg Slot.copy h
  have hn := congrArg Slot.node h
  have hv := congrArg Slot.bits h
  rcases x with ⟨v,x⟩|⟨γ,v⟩ <;> rcases y with ⟨w,y⟩|⟨δ,w⟩ <;>
    simp only [slot,Option.some.injEq] at hcopy hn hv
  · obtain rfl := Subtype.ext hn
    rw [hcopy,hv]
  · exact ((mem_sdiff.mp x.property).2 (hn.symm ▸ active_mem e δ)).elim
  · exact ((mem_sdiff.mp y.property).2 (hn ▸ active_mem e γ)).elim
  · obtain rfl := active_inj e hn
    obtain rfl := Subtype.ext hv
    rw [hcopy]

def list (n : ℕ) (p : ι → Y d) (e : Fin s ≃ ↥(u.erase r)) (x : Index u t s j)
    (i : Fin d) := full n p r (active e) (slot e x) i

/-- All pairs of distinct entries, in each coordinate, for every moment
j. In particular this covers j = 0, 1, 2. -/
theorem list_varies (h : TerminalData u t p r) (hs : Scoped n p)
    {x y : Index u t s j} (hne : x ≠ y) (i : Fin d) (c : ℤ) :
    list n p e x i - list n p e y i ≠ MvPolynomial.C c :=
  full_varies h hs (active_mem e) (valid_slot e h x) (valid_slot e h y)
    (fun hxy => hne (slot_injective e hxy)) i c

end Progressions.Terminal.Forms
