import Progressions.BoundedSelection

/-! Repeated extraction for slopes affine in each variable. At each step a
side may select either coefficient. This permits a different prescribed
monomial for every side. -/

open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BoundedSplit
open GCS

variable {G : Type} [AddCommGroup G] {s m H M R : ℕ}

abbrev Labels (m H : ℕ) := Fin m → Fin H

def extend (x : Labels m H) (i : Fin H) : Labels (m+1) H :=
  Fin.snoc (α := fun _ => Fin H) x i

/-- Recursively select a coefficient, processing the last variable first. -/
def Extract (H : ℕ) : (m : ℕ) → (Labels m H → G) → G → Prop
  | 0, F, c => ∀ x, F x = c
  | m+1, F, c => ∃ (A B : Labels m H → G) (b : Bool),
      (∀ x i, F (extend x i) = affine (A x) (B x) (pick i)) ∧
      Extract H m (fun x => select b (A x) (B x)) c

theorem Extract.scale {F : Labels m H → G} {c : G} (h : Extract H m F c) (u : ℤ) :
    Extract H m (fun x => u • F x) (u • c) := by
  induction m with
  | zero =>
    rw [Extract] at *
    intro x
    rw [h x]
  | succ m ih =>
    rw [Extract] at *
    obtain ⟨A,B,b,he,hc⟩ := h
    refine ⟨fun x => u • A x,fun x => u • B x,b,?_,?_⟩
    · intro x i
      rw [he,affine,affine,smul_add,smul_comm u]
    · have hh := ih hc
      cases b <;> exact hh

def count : ℕ → ℕ → ℕ
  | 0,s => s
  | m+1,s => count m (width s)

/-- Map a final direction to its original side. -/
def source : (m s : ℕ) → Fin (count m s) → Fin s
  | 0, _ => fun i => i
  | m+1, s => fun i => index s (source m (width s) i)

theorem count_pos (m s : ℕ) [NeZero s] : 0 < count m s := by
  induction m generalizing s with
  | zero => exact NeZero.pos s
  | succ m ih =>
    let : NeZero (width s) := ⟨width_pos.ne'⟩
    exact ih (width s)

/-- The common positive multiplier can depend on the desired lower bound. -/
def scaled (m K : ℕ) (c : Fin s → G) (i : Fin (count m s)) :=
  (K:ℤ) • c (source m s i)

def lengths (m H M R : ℕ) : Prop :=
  if m = 0 then M = R else H^(2*m) * R ≤ M

theorem next_length (h : lengths (m+1) H M R) : H^2 * (H^(2*m) * R) ≤ M := by
  simp only [lengths,Nat.succ_ne_zero,if_false] at h
  rwa [← mul_assoc,← pow_add,show 2 + 2*m = 2*(m+1) by ring]

theorem tail_length : lengths m H (H^(2*m) * R) R := by
  unfold lengths
  split
  · subst m
    simp
  · exact le_rfl

theorem average_extend (F : Labels (m+1) H → ℝ) :
    average F = average (fun x : Labels m H => average (fun i : Fin H => F (extend x i))) := by
  rw [← average_equiv (Fin.snocEquiv (fun _ => Fin H)),av_prod,average_comm]
  rfl

variable [Fintype G]

theorem stage {δ η : ℝ} {T : ℕ}
    (hs : ∀ (A B : Labels m H → Fin s → G) (b : Fin s → Bool) (f : G → ℝ),
      (∀ x, |f x| ≤ 1) →
      δ ≤ average (fun x => average (fun i : Fin H =>
        power (sides M (moving (A x) (B x) (pick i))) f)) →
      η ≤ average (fun x => power (sides R (output T b (A x) (B x))) f))
    (Q : Labels (m+1) H → Fin s → G) (c : Fin s → G)
    (hc : ∀ j, Extract H (m+1) (fun x => Q x j) (c j))
    (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hav : δ ≤ average (fun x => power (sides M (Q x)) f)) :
    ∃ D : Labels m H → Fin (width s) → G,
      (∀ j, Extract H m (fun x => D x j) ((T.factorial:ℤ) • c (index s j))) ∧
      η ≤ average (fun x => power (sides R (D x)) f) := by
  simp only [Extract] at hc
  choose A B b he ht using hc
  refine ⟨fun x => output T b (fun j => A j x) (fun j => B j x),?_,?_⟩
  · intro j
    exact (ht (index s j)).scale _
  · apply hs (fun x j => A j x) (fun x j => B j x) b f hf
    rw [average_extend] at hav
    have hq (x : Labels m H) (i : Fin H) :
        Q (extend x i) = moving (fun j => A j x) (fun j => B j x) (pick i) := by
      funext j
      exact he j x i
    simpa only [hq] using hav

/-- Extraction for arbitrarily many parameters and directions. The final
length `R` is free. Each eliminated parameter requires a factor `H²` of
separation between the successive sample lengths. -/
theorem extract_many (m s : ℕ) [NeZero s] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K P : ℕ) (η : ℝ), 0 < K ∧ 0 < P ∧ 0 < η ∧
    ∀ H M R : ℕ, ∀ [NeZero M] [NeZero R], P ≤ H → lengths m H M R →
    ∀ {G : Type} [Fintype G] [AddCommGroup G] (Q : Labels m H → Fin s → G) (c : Fin s → G),
      (∀ j, Extract H m (fun x => Q x j) (c j)) →
      ∀ f : G → ℝ, (∀ x, |f x| ≤ 1) →
      δ ≤ average (fun x => power (sides M (Q x)) f) →
      η ≤ power (sides R (scaled m K c)) f := by
  induction m generalizing s δ with
  | zero =>
    refine ⟨1,1,δ,Nat.one_pos,Nat.one_pos,hδ,?_⟩
    intro H M R instM instR hH hlen G instG addG Q c hc f hf hav
    have he : M = R := hlen
    subst M
    have hq (x : Labels 0 H) : Q x = scaled 0 1 c := by
      funext j
      simp only [scaled,Nat.cast_one,one_smul,source]
      exact hc j x
    simp only [hq,average_const] at hav
    exact hav
  | succ m ih =>
    let : NeZero (width s) := ⟨width_pos.ne'⟩
    obtain ⟨T,P,η,_,hp,hη,hstep⟩ := select_many s hδ
    obtain ⟨K,P',ζ,hK,_,hζ,hrec⟩ := ih (width s) hη
    refine ⟨K*T.factorial,max P P',ζ,Nat.mul_pos hK (Nat.factorial_pos _),
      hp.trans_le (le_max_left _ _),hζ,?_⟩
    intro H M R instM instR hH hlen G instG addG Q c hc f hf hav
    obtain ⟨hH,hH'⟩ := max_le_iff.mp hH
    have hpos := hp.trans_le hH
    let : NeZero H := ⟨hpos.ne'⟩
    let L := H^(2*m)*R
    let : NeZero L := ⟨(Nat.mul_pos (pow_pos hpos _) (NeZero.pos R)).ne'⟩
    obtain ⟨D,hD,hlarge⟩ := stage (T := T)
      (fun A B b => hstep H M L hH (next_length hlen) A B b) Q c hc f hf hav
    have hh := hrec H L R hH' tail_length D _ hD f hf hlarge
    have he : scaled m K (fun j => (T.factorial:ℤ) • c (index s j)) =
        scaled (m+1) (K*T.factorial) c := by
      funext j
      simp only [scaled,source,Nat.cast_mul,mul_smul]
    rw [he] at hh
    exact hh

end Progressions.BoundedSplit
