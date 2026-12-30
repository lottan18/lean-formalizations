import Progressions.BadPrimeZetaTail
import Progressions.EulerExpand
import Progressions.EulerZeta

/-! Separating the collision-dependent part of the finite Euler product
from a product of one-coordinate kernels. -/

open Finset Real PrimeLattice.IndependentBases

noncomputable section
namespace Progressions.Selberg


open PrimeBounds
open scoped SchwartzMap
variable {w b : ℕ} {R : ℝ}

def windowCore (w : ℕ) (R : ℝ) (v : ℝ × ℝ) :=
  (scale (primorial w) R : ℂ) *
    ∏ p ∈ BadPrime.window w (R ^ log R), pairLocal (z R v.1) (z R v.2) p

def tailAdjust (R : ℝ) (v : ℝ × ℝ) :=
  pairPartial (z R v.1) (z R v.2) (R ^ log R) / pairLimit (z R v.1) (z R v.2)

theorem z_positive (hR : 1 < R) (t : ℝ) : 0 < (z R t).re := by
  rw [z_re]
  exact one_div_pos.mpr (log_pos hR)

variable {α : Type} [Fintype α] [DecidableEq α]

def windowRatio (w b : ℕ) (R : ℝ) (h : α → ℤ) (t : α → ℝ × ℝ) :=
  ∏ p ∈ BadPrime.window w (R ^ log R),
    ratioAt (primorial w) b h (leftZ R t) (rightZ R t) p

theorem windowRatio_bound {J : ℕ} (hR : 1 < R) (hJ : Fintype.card α ≤ J)
    (w b : ℕ) (h : α → ℤ) (t : α → ℝ × ℝ) :
    ‖windowRatio w b R h t - 1‖+1 ≤ exp (cost J *
      (squareTail w + badMass w (R ^ log R) h)) :=
  window_comparison hJ _ _ _ _ (fun i => (z_positive hR (t i).1).le)
    (fun i => (z_positive hR (t i).2).le)

theorem integrand_window (hR : 1 < R) (hw : (w:ℝ) ≤ R^log R) (hb : Nat.Coprime b (primorial w))
    (ψ : 𝓢(ℝ, ℂ)) (h : α → ℤ) (t : α → ℝ × ℝ) :
    integrand (smallPrimes (R^log R)) ψ (primorial w) b R h t =
      kernel ψ t * (∏ i, windowCore w R (t i)) * windowRatio w b R h t := by
  have hs : euler (smallPrimes w) (primorial w) b h (leftZ R t) (rightZ R t) = 1 := by
    apply prod_eq_one
    intro p hp
    obtain ⟨hp,hpw⟩ := mem_smallPrimes.mp hp
    exact localFactor_small hp (hp.dvd_primorial_iff.mpr (Nat.cast_le.mp hpw)) hb _ _ _
  let a := fun p => shiftPower p ∘ leftZ R t
  let c := fun p => shiftPower p ∘ rightZ R t
  have hE : euler (smallPrimes (R^log R)) (primorial w) b h (leftZ R t) (rightZ R t) =
      (∏ p ∈ BadPrime.window w (R^log R), approximate p (a p) (c p)) * windowRatio w b R h t := by
    unfold euler at hs ⊢
    rw [primes_partition hw,prod_union (disjoint_window _ _),hs,one_mul,windowRatio,
      ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hpr := (BadPrime.mem_window.mp hp).1
    have hn : approximate p (a p) (c p) ≠ 0 :=
      approximate_ne hpr (fun i => norm_shift_le hpr.pos hR (t i).1)
        (fun i => norm_shift_le hpr.pos hR (t i).2)
    exact (mul_div_cancel₀ _ hn).symm
  rw [integrand,hE]
  simp only [windowCore,prod_mul_distrib,prod_const,card_univ]
  rw [prod_comm (s:=univ) (t:=BadPrime.window w (R^log R))]
  simp only [approximate,a,c,Function.comp_apply,leftZ,rightZ,pairLocal]
  ring

end Progressions.Selberg
