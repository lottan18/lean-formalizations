import Progressions.Sieve
import Progressions.Corollaries
open Finset Real
noncomputable section
namespace Progressions
open Twins

variable {d N W B : ℕ} {H : Finset ℕ} {η ε : ℝ} {χ : ℝ → ℝ} {A : Finset (Vec d)}

/-- The prime lattice takes H = {0}. Generalized twins take d = 1. -/
def OnSupport (A : Finset (Vec d)) (H : Finset ℕ) (ε : ℝ) : Prop :=
  ∀ z ∈ A, ∀ i, 0 < z i ∧ Rough (∏ h ∈ H, (z i + h)) ((z i:ℝ)^ε)

def majorant (H : Finset ℕ) (χ : ℝ → ℝ) (W : ℕ) (η : ℝ) (b : Vec d) (x : Box d N) : ℝ :=
  ∏ i, ∏ h ∈ H, localWeight χ W ((N:ℝ)^η) (restored W b x i + h)

theorem majorant_nonneg (hw : 0 < W) (hN : 1 < N) (hη : 0 < η)
    (b : Vec d) (x : Box d N) : 0 ≤ majorant H χ W η b x :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ =>
    local_nonneg _ hw (one_lt_rpow (by exact_mod_cast hN : (1:ℝ) < N) hη) _

theorem dominated [NeZero N] (hχ : Cutoff χ) (hw : 0 < W) (hN : 1 < N)
    (hB : N ≤ B^2) (hη : 0 < η) (hε : 0 < ε) (hlt : η < ε/2)
    (ha : OnSupport A H ε) (b : Vec d) :
    Bounded (N:=N) (weight A W B b (amplitude W N η (H.card*d))) (majorant H χ W η b) := by
  classical
  intro x
  by_cases hx : x ∈ points A W B b N
  · rw [weight,if_pos hx]
    refine ⟨(amplitude_pos hw hN hη _).le,?_⟩
    have h : window B x ∧ restored W b x ∈ A := (mem_filter.mp hx).2
    let c := η/10 * scale W N
    have hc : 0 < c := mul_pos (by positivity) (scale_pos hw (by exact_mod_cast hN))
    have heq : amplitude W N η (H.card*d) = ∏ _i : Fin d, ∏ _h ∈ H, c := by
      simp [amplitude,c,pow_mul]
    rw [heq]
    refine prod_le_prod (fun i _ => prod_nonneg fun _ _ => hc.le) (fun i _ => ?_)
    have hz := ha _ h.2 i
    have hb : B ≤ restored W b x i :=
      (h.1 i).1.trans ((Nat.le_mul_of_pos_left _ hw).trans (Nat.le_add_right _ _))
    have hr := rough_interior hε hlt hN (hB.trans (Nat.pow_le_pow_left hb 2))
    refine prod_le_prod (fun _ _ => hc.le) fun a ha' =>
      local_lower hχ hw hN hη (Nat.add_pos_left hz.1 a) ?_
    intro p hp hpd
    exact hr.trans (hz.2 p hp (hpd.trans (dvd_prod_of_mem _ ha')))
  · rw [weight,if_neg hx]
    exact ⟨le_rfl,majorant_nonneg hw hN hη b x⟩

theorem prime_support {X : ℕ} (ha : A ⊆ primeBox d X) : OnSupport A {0} (1/2) := by
  intro v hv i
  have hvp := (mem_primeBox v).mp (ha hv) |>.1 i
  refine ⟨hvp.pos, fun p hp hpd => ?_⟩
  simp only [prod_singleton,add_zero] at hpd
  have he := (Nat.prime_dvd_prime_iff_eq hp hvp).mp hpd
  rw [he]
  simpa using rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hvp.one_lt : (1:ℝ)<v i)
    (show (1:ℝ)/2 < 1 by norm_num)

def embedOne (z : ℕ) : Vec 1 := fun _ => z

theorem embedOne_inj : Function.Injective embedOne :=
  fun _ _ he => congrFun he 0

theorem twin_support {m X : ℕ} {S : Finset ℕ} (ha : S ⊆ ambient H m ε X) :
    OnSupport (S.image embedOne) H ε := by
  classical
  intro v hv i
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  have he := mem_filter.mp (ha hz)
  exact ⟨(mem_Icc.mp he.1).1,he.2.1⟩

end Progressions
