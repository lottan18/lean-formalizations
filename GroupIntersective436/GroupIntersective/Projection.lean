import GroupIntersective.GridKernel

/-! Orthogonal projection onto level d in the lifted product space. -/
noncomputable section
open Finset Function
open scoped Classical ComplexConjugate
namespace GroupIntersective.GS

def raw (H : Finset ℤ) (g : ℤ → ℂ) : Family :=
  fun S x => ∑ n ∈ H, g n * (kernel S n x:ℂ)

def layer (H : Finset ℤ) (g : ℤ → ℂ) (d : ℕ) : Family :=
  fun S x => if S.card = d then raw H g S x else 0

variable {H : Finset ℤ} {S Q : Finset ℕ} {g : ℤ → ℂ} {d : ℕ}

theorem layer_homogeneous (H : Finset ℤ) (g : ℤ → ℂ) (d : ℕ) :
    Homogeneous (layer H g d) d := fun _ h _ => by simp [layer,h]

theorem layer_centered (H : Finset ℤ) (g : ℤ → ℂ) (d : ℕ) :
    Centered (layer H g d) := by
  constructor
  · intro S x y h
    simp only [layer,raw,kernel_local S _ h]
  · intro S q hq x
    by_cases h : S.card = d
    · simp only [layer,h,if_true,raw]
      rw [sum_comm]
      refine sum_eq_zero fun n hn => ?_
      rw [←mul_sum,←Complex.ofReal_sum,kernel_center S n hq]
      simp
    · simp [layer,h]

theorem raw_norm (H : Finset ℤ) (g : ℤ → ℂ) (hp : ∀ q ∈ S, 0 < q) (x : Point) :
    ‖raw H g S x‖ ≤ (∑ n ∈ H, ‖g n‖) * (modulus S:ℝ) := by
  rw [raw,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (kernel_bound hp _ _) (norm_nonneg _)

theorem raw_pairing (H : Finset ℤ) (g : ℤ → ℂ) (hp : ∀ q ∈ S, 0 < q) :
    avg S (fun x => ‖raw H g S x‖^2) =
      ∑ n ∈ H, (g n * conj (raw H g S (residues n))).re := by
  have e (x : Point) : ‖raw H g S x‖^2 =
      ∑ n ∈ H, ∑ k ∈ H, (g n * conj (g k)).re * (kernel S k x * kernel S n x) := by
    have ee (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
      rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    rw [ee]
    simp only [raw,map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum,Complex.re_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => sum_congr rfl fun k _ => ?_
    rw [show g n * (kernel S n x:ℂ) * (conj (g k) * (kernel S k x:ℂ)) =
      (g n*conj (g k)) * ((kernel S k x * kernel S n x:ℝ):ℂ) by push_cast; ring]
    simp
  simp only [e,avg_sum,avg_mul,kernel_project hp]
  simp only [raw,map_sum,map_mul,Complex.conj_ofReal,
    mul_sum,Complex.re_sum]
  refine sum_congr rfl fun n _ => sum_congr rfl fun k _ => ?_
  rw [←mul_assoc]
  simp

theorem layer_pairing (H : Finset ℤ) (g : ℤ → ℂ) (d : ℕ)
    (hp : ∀ q ∈ Q, 0 < q) :
    mass (layer H g d) Q =
      ∑ n ∈ H, (g n * conj (block (layer H g d) Q ∅ (residues n))).re := by
  simp only [mass,block,union_empty,map_sum,mul_sum,Complex.re_sum]
  rw [sum_comm (s := H)]
  refine sum_congr rfl fun S hs => ?_
  by_cases h : S.card = d
  · simpa only [layer,h,if_true] using raw_pairing H g (S := S)
      (fun q hq => hp q (mem_powerset.mp hs hq))
  · simp [layer,h,avg]

theorem layer_mass_le (H : Finset ℤ) (g : ℤ → ℂ) (d : ℕ)
    (hp : ∀ q ∈ Q, 0 < q) :
    mass (layer H g d) Q ≤ ∑ n ∈ H, ‖g n‖ * ‖block (layer H g d) Q ∅ (residues n)‖ := by
  rw [layer_pairing H g d hp]
  exact sum_le_sum fun n _ => (Complex.re_le_norm _).trans (by simp)


theorem kernel_union (h : Disjoint S Q) (x y : Point) (n : ℤ) :
    kernel (S ∪ Q) n (patch Q x y) = kernel S n x * kernel Q n y := by
  have ha : kernel S n (patch Q x y) = kernel S n x :=
    kernel_local _ _ fun i hi => by simp [patch,disjoint_left.mp h hi]
  have hb : kernel Q n (patch Q x y) = kernel Q n y :=
    kernel_local _ _ fun i hi => by simp [patch,hi]
  rw [kernel,prod_union h,←ha,←hb]
  rfl

theorem layer_deriv (H : Finset ℤ) (g : ℤ → ℂ) (Q : Finset ℕ) (x : Point)
    (hs : S.card ≤ d) :
    deriv (layer H g d) Q S x =
      mass (layer H (fun n => g n * (kernel S n x:ℂ)) (d-S.card)) (Q \ S) := by
  refine sum_congr rfl fun T ht => avg_congr fun y _ => ?_
  have hst : Disjoint S T := disjoint_sdiff.mono_right (mem_powerset.mp ht)
  have he : (S ∪ T).card = d ↔ T.card = d - S.card := by
    rw [card_union_of_disjoint hst]; omega
  simp only [layer,he,raw,kernel_union hst,Complex.ofReal_mul,mul_assoc]

theorem mass_zero (H : Finset ℤ) (g : ℤ → ℂ) (Q : Finset ℕ) :
    mass (layer H g 0) Q = ‖∑ n ∈ H, g n‖^2 := by
  rw [mass,sum_eq_single ∅]
  · simp [layer,raw,kernel]
  · exact fun S _ h => by simp [layer,h,avg]
  · simp

end GroupIntersective.GS
