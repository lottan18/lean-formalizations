import FunctionFieldBourgain.Torus
import FunctionFieldBourgain.Transfer

/-! Sections 2, 7 and 11. Fourier transforms of finite convolutions on
the polynomial lattice. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F ι κ : Type*} [Field F] [Fintype F] [Fintype ι]

def hat (g : (ι → F[X]) → ℂ) (α : ι → Torus F) := ∑' x, g x * phase α (-x)

theorem hat_sub {g h : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) (hh : HasFiniteSupport h)
    (α : ι → Torus F) : hat (g-h) α = hat g α - hat h α := by
  simp only [hat,Pi.sub_apply,sub_mul]
  exact (summable_of_hasFiniteSupport (hg.mul_left (fun x => phase α (-x)))).tsum_sub
    (summable_of_hasFiniteSupport (hh.mul_left _))

theorem hat_shift (g : (ι → F[X]) → ℂ) (α : ι → Torus F) (a : ι → F[X]) :
    hat (fun x => g (x+a)) α = phase α a * hat g α := by
  unfold hat
  rw [← (Equiv.addRight a).tsum_eq (fun x => g x * phase α (-x)),← tsum_mul_left]
  apply tsum_congr
  intro x
  change _ = phase α a * (g (x+a) * phase α (-(x+a)))
  rw [mul_left_comm,← phase_add,show a + -(x+a) = -x by abel]

def conv (s : Finset κ) (u : κ → ι → F[X]) (K : κ → ℂ) (c : ℂ)
    (g : (ι → F[X]) → ℂ) (x : ι → F[X]) := c * ∑ a ∈ s, K a * g (x + u a)

omit [Fintype F] [Fintype ι] in
theorem conv_finite (s : Finset κ) (u : κ → ι → F[X]) (K : κ → ℂ) (c : ℂ)
    {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) : HasFiniteSupport (conv s u K c g) := by
  have h (a) : HasFiniteSupport (fun x => K a * g (x + u a)) :=
    HasFiniteSupport.mul_right (fun _ => K a) (hg.comp_of_injective (add_left_injective _))
  exact HasFiniteSupport.mul_right (fun _ => c) (HasFiniteSupport.sum h s)

theorem hat_conv (s : Finset κ) (u : κ → ι → F[X]) (K : κ → ℂ) (c : ℂ)
    {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) (α : ι → Torus F) :
    hat (conv s u K c g) α = (c * ∑ a ∈ s, K a * phase α (u a)) * hat g α := by
  have hs (a) (_ : a ∈ s) : Summable (fun x => K a * (g (x + u a) * phase α (-x))) :=
    summable_of_hasFiniteSupport (HasFiniteSupport.mul_right (fun _ => K a)
      ((hg.comp_of_injective (add_left_injective (u a))).mul_left (fun x => phase α (-x))))
  unfold hat conv
  simp only [mul_assoc,sum_mul]
  rw [tsum_mul_left,Summable.tsum_finsetSum hs]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [tsum_mul_left]
  exact congrArg (K a * ·) (hat_shift g α (u a))

theorem physical_finite (l : ι → ℕ) (K : (ι → F[X]) → ℂ) {g : (ι → F[X]) → ℂ}
    (hg : HasFiniteSupport g) : HasFiniteSupport (physical l K g) :=
  conv_finite (rectangle F l) id K ((Fintype.card F:ℂ)⁻¹ ^ ∑ i, l i) hg

def weyl (r : ι → ℕ) (n : ℕ) (α : ι → Torus F) :=
  (Fintype.card F:ℂ)⁻¹ ^ n * ∑ f ∈ ball F n, phase α (momentCurve r f)

omit [Fintype ι] in
theorem discrete_eq_conv (r : ι → ℕ) (n : ℕ) (g : (ι → F[X]) → ℂ) :
    discreteAvg r g n = conv (ball F n) (momentCurve r) (fun _ => 1)
      ((Fintype.card F:ℂ)⁻¹^n) g := by
  funext x
  simp [discreteAvg,conv]

theorem discrete_finite (r : ι → ℕ) (n : ℕ) {g : (ι → F[X]) → ℂ}
    (hg : HasFiniteSupport g) : HasFiniteSupport (discreteAvg r g n) := by
  rw [discrete_eq_conv]
  exact conv_finite (ball F n) (momentCurve r) (fun _ => 1) ((Fintype.card F:ℂ)⁻¹^n) hg

theorem hat_discrete (r : ι → ℕ) (n : ℕ) {g : (ι → F[X]) → ℂ}
    (hg : HasFiniteSupport g) (α : ι → Torus F) :
    hat (discreteAvg r g n) α = weyl r n α * hat g α := by
  rw [discrete_eq_conv]
  simpa only [one_mul,weyl] using
    hat_conv (ball F n) (momentCurve r) (fun _ => 1) ((Fintype.card F:ℂ)⁻¹^n) hg α

def arcKernel (s : Finset κ) (β : κ → ι → Torus F) (w : κ → ℂ) (a : ι → F[X]) :=
  ∑ i ∈ s, w i * phase (β i) (-a)

def arcSymbol (s : Finset κ) (β : κ → ι → Torus F) (w : κ → ℂ)
    (l : ι → ℕ) (α : ι → Torus F) :=
  ∑ i ∈ s, if InBox l (α - β i) then w i else 0

theorem hat_physical (l : ι → ℕ) (s : Finset κ) (β : κ → ι → Torus F) (w : κ → ℂ)
    {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) (α : ι → Torus F) :
    hat (physical l (arcKernel s β w) g) α = arcSymbol s β w l α * hat g α := by
  have hh := hat_conv (rectangle F l) id (arcKernel s β w)
    ((Fintype.card F:ℂ)⁻¹ ^ ∑ i, l i) hg α
  unfold physical
  rw [show hat (fun x => _ * ∑ a ∈ rectangle F l, arcKernel s β w a * g (x+a)) α = _
    from hh]
  congr 1
  simp only [arcKernel,sum_mul,id_eq,mul_assoc,← phase_sub_freq]
  rw [sum_comm,mul_sum,arcSymbol]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,mul_left_comm,geometric]
  split <;> simp

end FunctionFieldBourgain
