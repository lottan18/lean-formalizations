import LottTheorems.Simplex.LocalDensity

/-! Stabilization of local Gram counts. The projection from one modulus
to the preceding one has a free digit in every coordinate. A symmetric
matrix in its kernel is instead encoded by one digit per upper entry. -/
namespace LottTheorems.Simplex.LocalGram
noncomputable section
open Matrix Finset
variable {k d p t : ℕ}

abbrev Sym (k : ℕ) (R : Type) := Matrix (Fin k) (Fin k) R

def gram {R : Type} [CommRing R] (X : Rows k d R) : Sym k R := Matrix.of X * (Matrix.of X)ᵀ

def proj (p t : ℕ) : ZMod (p^(t+1)) →+* ZMod (p^t) :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_succ t)) _

def down (X : Rows k d (ZMod (p^(t+1)))) : Rows k d (ZMod (p^t)) := fun i j => proj p t (X i j)

theorem gram_down (X : Rows k d (ZMod (p^(t+1)))) :
    gram (down X) = (proj p t).mapMatrix (gram X) := by
  ext i j
  simp [gram, Matrix.mul_apply, down]

def adjoin (w : Rows k d (ZMod (p^t)) × Rows k d (ZMod p)) : Rows k d (ZMod (p^(t+1))) :=
  red (p^(t+1)) (liftRows p t (rep w.1) w.2)

theorem down_adjoin [NeZero p] (w : Rows k d (ZMod (p^t)) × Rows k d (ZMod p)) :
    down (adjoin w) = w.1 := by
  have h : down (adjoin w) = red (p^t) (liftRows p t (rep w.1) w.2) := by
    funext i j
    simp [down,adjoin,red]
  rw [h,red_lift_of_dvd _ _ _ dvd_rfl,red_rep]

theorem adjoin_bijective [NeZero p] :
    Function.Bijective (adjoin (p:=p) (t:=t) (k:=k) (d:=d)) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨U,H⟩ ⟨V,L⟩ he
    have huv := congrArg down he
    simp only [down_adjoin] at huv
    subst V
    have hh : H = L := lift_digit_inj (t:=t) (rep U) he
    rw [hh]
  · simp only [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_zmod,pow_succ p t,mul_pow]

abbrev Near (G : Sym k (ZMod (p^(t+1)))) (d : ℕ) :=
  {W : Rows k d (ZMod (p^(t+1))) // gram (down W) = (proj p t).mapMatrix G}

theorem near_card [NeZero p] (G : Sym k (ZMod (p^(t+1)))) (d : ℕ) :
    Nat.card (Near G d) =
    Nat.card {U : Rows k d (ZMod (p^t)) // gram U = (proj p t).mapMatrix G} * p^(d*k) := by
  let S := {U : Rows k d (ZMod (p^t)) // gram U = (proj p t).mapMatrix G}
  let f : S × Rows k d (ZMod p) → Near G d := fun w =>
    ⟨adjoin (w.1.val,w.2), by rw [down_adjoin]; exact w.1.property⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨U,hU⟩,H⟩ ⟨⟨V,hV⟩,L⟩ he
      have h : adjoin (t:=t) (U,H) = adjoin (V,L) := congrArg Subtype.val he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (adjoin_bijective.1 h)
      rfl
    · rintro ⟨W,hW⟩
      obtain ⟨⟨U,H⟩,rfl⟩ := adjoin_bijective.2 W
      rw [down_adjoin] at hW
      exact ⟨(⟨U,hW⟩,H),rfl⟩
  have hc := Nat.card_congr (Equiv.ofBijective f hf)
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_zmod,Nat.card_fin,← pow_mul] using hc.symm

def digit (p t : ℕ) (a : ZMod p) : ZMod (p^(t+1)) :=
  (p : ZMod (p^(t+1)))^t * (a.val : ZMod (p^(t+1)))

theorem proj_digit (a : ZMod p) : proj p t (digit p t a) = 0 := by
  rw [digit,map_mul,map_pow,map_natCast, ← Nat.cast_pow, ZMod.natCast_self,zero_mul]

theorem digit_injective [NeZero p] : Function.Injective (digit p t) := by
  intro a b he
  have h : (((p:ℤ)^t * a.val : ℤ) : ZMod (p^(t+1))) = ((p:ℤ)^t * b.val : ℤ) := by
    simpa [digit] using he
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← mul_sub] at h
  have hd : (p:ℤ) ∣ (b.val:ℤ) - a.val := by
    apply (mul_dvd_mul_iff_left (a:=(p:ℤ)^t)
      (pow_ne_zero _ (by exact_mod_cast NeZero.ne p : (p:ℤ) ≠ 0))).mp
    simpa [pow_succ] using h
  simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub a.val b.val p).mpr hd

theorem digit_surj [NeZero p] (x : ZMod (p^(t+1))) (hx : proj p t x = 0) :
    ∃ a, digit p t a = x := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  obtain ⟨u,rfl⟩ := hx
  let a : ZMod p := u
  have hu : ((a.val:ℤ) : ZMod p) = (u : ZMod p) := by simp [a]
  have hd : ((((p^t:ℕ):ℤ) * a.val : ℤ) : ZMod (p^(t+1))) = (((p^t:ℕ):ℤ) * u : ℤ) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← mul_sub, pow_succ, Nat.cast_mul]
    exact mul_dvd_mul_left _ ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hu)
  exact ⟨a,by simpa [digit] using hd⟩

def symmetricDigit (F : Upper k → ZMod p) (i j : Fin k) : ZMod p :=
  if h : i ≤ j then F (pair i j h) else F (pair j i (le_of_not_ge h))

theorem symmetricDigit_comm (F : Upper k → ZMod p) (i j : Fin k) :
    symmetricDigit F i j = symmetricDigit F j i := by
  unfold symmetricDigit
  rcases lt_trichotomy i j with h|h|h
  · rw [dif_pos h.le, dif_neg (not_le.mpr h)]
  · subst j; rfl
  · rw [dif_neg (not_le.mpr h),dif_pos h.le]

def errorMatrix (t : ℕ) (F : Upper k → ZMod p) : Sym k (ZMod (p^(t+1))) :=
  Matrix.of fun i j => ((symmetricDigit F i j).val : ZMod (p^(t+1)))

theorem errorMatrix_symm (t : ℕ) (F : Upper k → ZMod p) :
    (errorMatrix t F)ᵀ = errorMatrix t F := by
  ext i j
  simp only [transpose_apply,errorMatrix,of_apply,symmetricDigit_comm F j i]

def defect (t : ℕ) (F : Upper k → ZMod p) : Sym k (ZMod (p^(t+1))) :=
  (p : ZMod (p^(t+1)))^t • errorMatrix t F

theorem defect_inj [NeZero p] : Function.Injective (defect (p:=p) (k:=k) t) := by
  intro F F' he
  funext s
  have h : digit p t (symmetricDigit F (left s) s.1) =
      digit p t (symmetricDigit F' (left s) s.1) :=
    congrArg (fun M => M (left s) s.1) he
  have he' := digit_injective h
  simp only [symmetricDigit,dif_pos (left_le s)] at he'
  exact he'

theorem proj_defect (t : ℕ) (F : Upper k → ZMod p) :
    (proj p t).mapMatrix (defect t F) = 0 := by
  ext i j
  exact proj_digit (symmetricDigit F i j)

theorem defect_surj [NeZero p] (A : Sym k (ZMod (p^(t+1))))
    (hs : Aᵀ = A) (ha : (proj p t).mapMatrix A = 0) :
    ∃ F, defect t F = A := by
  choose f hf using fun i j => digit_surj (A i j) (congrArg (fun M => M i j) ha)
  refine ⟨fun s => f (left s) s.1, ?_⟩
  ext i j
  change digit p t (symmetricDigit (fun s => f (left s) s.1) i j) = A i j
  unfold symmetricDigit
  split
  · exact hf i j
  · exact (hf j i).trans (congrArg (fun M => M i j) hs)

end
end LottTheorems.Simplex.LocalGram

