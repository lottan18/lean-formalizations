import Progressions.LocalMoments
open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification Real Filter
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Divisor
variable {d N W k : ℕ} {K u : ℝ} {χ : ℝ → ℝ}

abbrev triple (d k : ℕ) (H : Finset ℕ) :=
  (univ : Finset (Fin k)) ×ˢ ((univ : Finset (Fin d)) ×ˢ H)

abbrev number (d k : ℕ) (H : Finset ℕ) := d * H.card * k

theorem max_prod (H : Finset ℕ) (f : Fin k × Fin d × ℕ → ℝ)
    (hf : ∀ j, 0 ≤ f j) :
    (∏ i : Fin k, ((∏ a : Fin d, ∏ h ∈ H, f (i,a,h)) + 1)) ≤
      2^k * (1 + ∑ j ∈ triple d k H, f j ^ (number d k H + 1)) := by
  let S := triple d k H
  let n := number d k H
  have hex : ∃ R : ℝ, 1 ≤ R ∧ (∀ j ∈ S, f j ≤ R) ∧
      R^n ≤ 1 + ∑ j ∈ S, f j ^ (n+1) := by
    have hnn : 0 ≤ ∑ j ∈ S, f j ^ (n+1) :=
      sum_nonneg fun j _ => pow_nonneg (hf j) _
    by_cases hc : ∀ j ∈ S, f j ≤ 1
    · exact ⟨1,le_rfl,hc,by simpa using hnn⟩
    push Not at hc
    obtain ⟨j,hj,hh⟩ := hc
    obtain ⟨a,ha,hmax⟩ := exists_max_image S f ⟨j,hj⟩
    have hu := (hh.trans_le (hmax j hj)).le
    have ht := single_le_sum (f:=fun j => f j ^ (n+1))
      (fun x _ => pow_nonneg (hf x) _) ha
    exact ⟨f a,hu,hmax,(pow_le_pow_right₀ hu (Nat.le_succ n)).trans (ht.trans (by linarith))⟩
  obtain ⟨R,hR,hub,hs⟩ := hex
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2^k))
  have he : (2:ℝ)^k * R^n = ∏ _i : Fin k, (2 * R^(H.card*d)) := by
    simp [n,number,mul_pow,← pow_mul,Nat.mul_comm d]
  rw [he]
  apply prod_le_prod (fun _ _ => add_nonneg
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => hf _) zero_le_one)
  intro i _
  have ht : (∏ a : Fin d, ∏ h ∈ H, f (i,a,h)) ≤ ∏ _a : Fin d, ∏ _ ∈ H, R := by
    apply prod_le_prod (fun _ _ => prod_nonneg fun _ _ => hf _)
    intro a _
    exact prod_le_prod (fun _ _ => hf _) (fun h hh => hub _ (by simp [S,triple,hh]))
  simp only [prod_const,card_univ,Fintype.card_fin,← pow_mul] at ht
  linarith [one_le_pow₀ hR (n:=H.card*d)]

def price (d k N D : ℕ) (H : Finset ℕ) (K : ℝ) :=
  let n := number d k H + 1
  2^k * (1 + (triple d k H).card *
    ((log N * K^2)^n * ((D:ℝ) * (1+log D)^(2^(2*n))/N)))

theorem correlation [NeZero N] (hw : 0 < W) (hN : 1 < N) (hu : 0 < u) (hu' : u ≤ 1)
    (hχ : ∀ t, |χ t| ≤ K) (H : Finset ℕ) (b : Vec d)
    {D : ℕ} (hD : ∀ i, ∀ h ∈ H, W*N+(b i+h) ≤ D)
    (p : Fin k → Box d N) :
    average (fun x => ∏ j, (majorant H χ W u b (x+p j) + 1)) ≤ price d k N D H K := by
  let f (a : Fin k × Fin d × ℕ) (x : Box d N) :=
    localWeight χ W ((N:ℝ)^u) (W * ((x+p a.1) a.2.1).val + (b a.2.1 + a.2.2))
  let n := number d k H + 1
  have hs (x : Box d N) : (∏ j, (majorant H χ W u b (x+p j) + 1)) ≤
      2^k * (1 + ∑ j ∈ triple d k H, f j x ^ n) := by
    simpa only [majorant,restored,Nat.add_assoc,f,n] using
      max_prod H (fun j => f j x) (fun _ => local_nonneg _ hw
        (one_lt_rpow (by exact_mod_cast hN : (1:ℝ) < N) hu) _)
  apply (average_mono hs).trans
  rw [average_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hadd (F : Box d N → ℝ) : average (fun x => 1 + F x) = 1 + average F := by
    simp only [average,sum_add_distrib,add_div]
    rw [show (∑ _x : Box d N, (1:ℝ)) / Fintype.card (Box d N) = 1 from average_const _]
  rw [hadd,average_finset_sum (triple d k H) (fun j x => f j x ^ n)]
  apply add_le_add le_rfl
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  rintro ⟨j,i,h⟩ hh
  let F (y : ZMod N) := localWeight χ W ((N:ℝ)^u) (W*y.val+(b i+h)) ^ n
  have h' : h ∈ H := (mem_product.mp (mem_product.mp hh).2).2
  exact (average_equiv (Equiv.addRight (p j)) (fun x => F (x i))).le.trans
    ((coordinate i F).le.trans (local_moment hw hN hu hu' hχ (hD i h h') n (Nat.succ_pos _)))

end Progressions.Divisor
