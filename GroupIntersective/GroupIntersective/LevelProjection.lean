import GroupIntersective.GridCRT
import GroupIntersective.Projection

/-! The product-space norm used in the induction is the arithmetic
Fourier energy, divided by X². -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace GroupIntersective.GS

variable {S Q : Finset ℕ} {X : ℝ}

private theorem phase_orthogonal (hp : ∀ q ∈ S, 0 < q)
    (hc : (↑S : Set ℕ).Pairwise Nat.Coprime) (n k : ℤ) :
    ∑ a ∈ numerators S, e (-(n:ℝ)*(a/modulus S)) * conj (e (-(k:ℝ)*(a/modulus S))) =
      (kernel S k (residues n):ℂ) := by
  have hs : kernel S k (residues n) = kernel S n (residues k) :=
    prod_congr rfl fun i _ => by simp only [pin,eq_comm]
  rw [hs,←spectrum hp hc n k]
  refine sum_congr rfl fun a _ => ?_
  rw [←e_neg,←e_add]
  congr 1
  push_cast
  ring

theorem layer_fourier (H : Finset ℤ) (f : ℤ → ℂ) (hp : ∀ q ∈ S, 0 < q)
    (hc : (↑S : Set ℕ).Pairwise Nat.Coprime) :
    ∑ a ∈ numerators S, ‖fourierSum H f ((a:ℝ)/modulus S)‖^2 =
      avg S (fun x => ‖raw H f S x‖^2) := by
  rw [raw_pairing H f hp]
  have ee (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp only [ee,fourierSum,raw,map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum,Complex.re_sum]
  conv_lhs => arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [←Complex.re_sum,←phase_orthogonal hp hc n k,mul_sum,mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  ring

theorem layer_energy (f : ℤ → ℂ) (d : ℕ) (X : ℝ) (hp : ∀ q ∈ Q, 0 < q)
    (hc : (↑Q : Set ℕ).Pairwise Nat.Coprime) :
    levelEnergy f X Q d = mass (layer (box X) f d) Q := by
  have hu : Q.powersetCard d = Q.powerset.filter (fun S => S.card = d) := by
    ext S; simp
  rw [levelEnergy,hu,sum_filter,mass]
  refine sum_congr rfl fun S hs => ?_
  have hs' := mem_powerset.mp hs
  by_cases h : S.card = d
  · simp only [if_pos h,layer]
    exact layer_fourier _ _ (fun q hq => hp q (hs' hq)) (hc.mono hs')
  · simp [layer,h,avg]

theorem norm_energy (f : ℤ → ℂ) (d : ℕ) (hX : 0 < X) (hp : ∀ q ∈ Q, 0 < q)
    (hc : (↑Q : Set ℕ).Pairwise Nat.Coprime) :
    levelEnergy f X Q d = X^2 *
      mass (layer (box X) (fun n => f n / (X:ℂ)) d) Q := by
  rw [layer_energy f d X hp hc,mass,mass,mul_sum]
  refine sum_congr rfl fun S hs => ?_
  rw [←avg_mul]
  refine avg_congr fun x _ => ?_
  have he : layer (box X) (fun n => f n / (X:ℂ)) d S x =
      layer (box X) f d S x / (X:ℂ) := by
    by_cases h : S.card = d
    · simp [layer,h,raw,div_mul_eq_mul_div,sum_div]
    · simp [layer,h]
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hX]
  field_simp

end GroupIntersective.GS
