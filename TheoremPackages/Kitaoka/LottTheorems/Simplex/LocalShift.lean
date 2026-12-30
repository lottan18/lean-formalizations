import LottTheorems.Simplex.LocalDigits

/-! A square-zero change of variables shifts the determinant-controlled
Gram fibers by an arbitrary final symmetric digit. This does not require
a unit minor, so it applies to singular classes and to the prime two. -/
namespace LottTheorems.Simplex.LocalGram
noncomputable section
open Matrix Finset
variable {k d p t : ℕ} {R : Type} [CommRing R]

def shift (c : R) (G E : Sym k R) : Sym k R := 1 + c • (E * G.adjugate)

theorem shift_inv {c : R} (hc : c*c = 0) (G E : Sym k R) :
    shift (-c) G E * shift c G E = 1 := by
  unfold shift
  rw [add_mul,one_mul,mul_add,mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    neg_mul,hc,neg_zero,zero_smul,add_zero,neg_smul,add_assoc,add_neg_cancel,add_zero]

theorem shift_image {c s : R} (hc : c*c = 0) {G E : Sym k R} (hg : Gᵀ = G) (he : Eᵀ = E)
    (hdet : 2*c*G.det = s) :
    shift c G E * G * (shift c G E)ᵀ = G + s • E := by
  let A := E * G.adjugate
  have hA : A * G = G.det • E := by
    rw [show A = E * G.adjugate from rfl,Matrix.mul_assoc,adjugate_mul,
      Matrix.mul_smul,Matrix.mul_one]
  have hB : G * Aᵀ = G.det • E := by
    simpa only [transpose_mul,hg,transpose_smul,he] using congrArg Matrix.transpose hA
  change (1 + c • A) * G * (1 + c • A)ᵀ = _
  rw [transpose_add,transpose_one,transpose_smul,add_mul,one_mul,Matrix.smul_mul,
    mul_add,mul_one,add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    hc,zero_smul,add_zero,hA,hB,smul_smul,add_assoc,← add_smul,← two_mul,← mul_assoc,hdet]

def act (M : Sym k R) (X : Rows k d R) : Rows k d R :=
  fun i j => (M * Matrix.of X) i j

theorem act_mul (A B : Sym k R) (X : Rows k d R) :
    act A (act B X) = act (A * B) X := by
  change (fun i j => (A * (B * Matrix.of X)) i j) = _
  rw [← Matrix.mul_assoc]
  rfl

@[simp] theorem act_one (X : Rows k d R) : act 1 X = X := by
  funext i j
  simp [act]

theorem gram_act (A : Sym k R) (X : Rows k d R) :
    gram (act A X) = A * gram X * Aᵀ := by
  change A * Matrix.of X * (A * Matrix.of X)ᵀ = _
  rw [transpose_mul]
  simp only [gram,Matrix.mul_assoc]

theorem gram_shift_inv {c s : R} (hc : c*c = 0) {G E : Sym k R} (hg : Gᵀ = G) (he : Eᵀ = E)
    (hdet : 2*c*G.det = s) (W : Rows k d R) (hw : gram W = G + s • E) :
    gram (act (shift (-c) G E) W) = G := by
  rw [gram_act,hw,← shift_image hc hg he hdet,← Matrix.mul_assoc,← Matrix.mul_assoc,
    shift_inv hc,Matrix.one_mul,Matrix.mul_assoc,← transpose_mul,shift_inv hc,
    transpose_one,Matrix.mul_one]

theorem near_card_shift [NeZero p] (G : Sym k (ZMod (p^(t+1)))) (d : ℕ)
    (hg : Gᵀ = G) {c : ZMod (p^(t+1))} (hc : c*c = 0)
    (hdet : 2*c*G.det = (p : ZMod (p^(t+1)))^t) :
    Nat.card (Near G d) =
      Nat.card {U : Rows k d (ZMod (p^(t+1))) // gram U = G} * p^(Nat.card (Upper k)) := by
  let S := {U : Rows k d (ZMod (p^(t+1))) // gram U = G}
  let W := fun (U : S) (F : Upper k → ZMod p) => act (shift c G (errorMatrix t F)) U.val
  have hw (U : S) (F : Upper k → ZMod p) : gram (W U F) = G + defect t F := by
    simp only [W, gram_act, U.property, shift_image hc hg (errorMatrix_symm t F) hdet,defect]
  let f : S × (Upper k → ZMod p) → Near G d := fun z =>
    ⟨W z.1 z.2, by rw [gram_down,hw,map_add,proj_defect,add_zero]⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨U,F⟩ ⟨V,L⟩ h
      have h' : W U F = W V L := congrArg Subtype.val h
      have he := congrArg gram h'
      rw [hw,hw] at he
      have hFL : F = L := defect_inj (add_left_cancel he)
      subst L
      have hUV := congrArg (act (shift (-c) G (errorMatrix t F))) h'
      simp only [W,act_mul,shift_inv hc,act_one] at hUV
      rw [show U = V from Subtype.ext hUV]
    · rintro ⟨Y,hY⟩
      have hs : (gram Y - G)ᵀ = gram Y - G := by
        simp [transpose_sub, gram, transpose_mul, hg]
      have hD : (proj p t).mapMatrix (gram Y - G) = 0 := by
        rw [map_sub,← gram_down, hY, sub_self]
      obtain ⟨F,hF⟩ := defect_surj _ hs hD
      have he : gram Y = G + defect t F := by rw [hF,add_sub_cancel]
      let U : S := ⟨act (shift (-c) G (errorMatrix t F)) Y,
        gram_shift_inv hc hg (errorMatrix_symm t F) hdet _ he⟩
      refine ⟨(U,F),Subtype.ext ?_⟩
      change act (shift c G (errorMatrix t F)) (act (shift (-c) G (errorMatrix t F)) Y) = _
      have hneg : (-c)*(-c) = 0 := by simpa using hc
      have hi := shift_inv hneg G (errorMatrix t F)
      rw [neg_neg] at hi
      rw [act_mul,hi,act_one]
  have h := Nat.card_congr (Equiv.ofBijective f hf)
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_zmod] using h.symm

end
end LottTheorems.Simplex.LocalGram

