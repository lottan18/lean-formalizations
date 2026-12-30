import FunctionFieldBourgain.Linear
import FunctionFieldBourgain.Projection

/-! Section 11. Factor a periodic kernel on a large degree box into a
fixed convolution and a linear average, by division with remainder. -/
noncomputable section
namespace FunctionFieldBourgain
open Finset Polynomial Function
open scoped ENNReal Classical
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

def monics (F : Type*) [Field F] [Fintype F] (s : ℕ) : Finset F[X] :=
  letI := Fintype.ofEquiv (Fin s → F)
    ((degreeLTEquiv F s).symm.toEquiv.trans (monicEquivDegreeLT s).symm)
  univ.map (Embedding.subtype fun f : F[X] => f.Monic ∧ f.natDegree = s)

@[simp] theorem mem_monics {s : ℕ} {h : F[X]} :
    h ∈ monics F s ↔ h.Monic ∧ h.natDegree = s := by simp [monics]

@[simp] theorem card_monics (s : ℕ) : (monics F s).card = Fintype.card F ^ s := by
  let e := ((degreeLTEquiv F s).symm.toEquiv.trans (monicEquivDegreeLT s).symm)
  let := Fintype.ofEquiv (Fin s → F) e
  rw [monics,card_map,card_univ]
  simpa using Fintype.card_congr e.symm

def period (F : Type*) [Field F] [Fintype F] (s : ℕ) := ∏ h ∈ monics F s, h

theorem period_monic (F : Type*) [Field F] [Fintype F] (s : ℕ) : (period F s).Monic := by
  exact monic_prod_of_monic _ _ (fun h hh => (mem_monics.mp hh).1)

theorem dvd_period {s : ℕ} {h : F[X]} (hh : h ∈ monics F s) : h ∣ period F s :=
  dvd_prod_of_mem (fun h => h) hh

theorem degree_period (F : Type*) [Field F] [Fintype F] (s : ℕ) :
    (period F s).natDegree = s * Fintype.card F ^ s := by
  rw [period,natDegree_prod _ _ (fun _ h => (mem_monics.mp h).1.ne_zero),
    sum_congr rfl (fun _ h => (mem_monics.mp h).2),sum_const,card_monics,smul_eq_mul,mul_comm]

theorem degree_period_ge (F : Type*) [Field F] [Fintype F] (s : ℕ) :
    2*s ≤ (period F s).natDegree := by
  rw [degree_period,mul_comm 2]
  by_cases h : s = 0
  · simp [h]
  · exact Nat.mul_le_mul_left _ ((Fintype.one_lt_card (α:=F)).trans_le
      (Nat.le_self_pow h (Fintype.card F)))

omit [Fintype F] in
theorem deg_reassemble {Q u b : F[X]} (hq : Q.Monic) {n : ℕ} (hn : Q.natDegree ≤ n)
    (hu : u.degree < ↑(n-Q.natDegree)) (hb : b.degree < ↑Q.natDegree) :
    (Q*u+b).degree < ↑n := by
  apply (degree_add_le _ _).trans_lt
  apply max_lt _ (hb.trans_le (WithBot.coe_le_coe.mpr hn))
  by_cases hz : u = 0
  · simp [hz]
  rw [degree_eq_natDegree hz] at hu
  rw [degree_eq_natDegree (mul_ne_zero hq.ne_zero hz),natDegree_mul hq.ne_zero hz]
  have hh : u.natDegree < n-Q.natDegree := WithBot.coe_lt_coe.mp hu
  have h : Q.natDegree+u.natDegree < n := by omega
  exact WithBot.coe_lt_coe.mpr h

omit [Fintype F] in
theorem div_bounds {Q : F[X]} (hq : Q.Monic) {n : ℕ} (hn : Q.natDegree ≤ n)
    {f : F[X]} (hf : f.degree < ↑n) :
    (f /ₘ Q).degree < ↑(n-Q.natDegree) ∧ (f %ₘ Q).degree < ↑Q.natDegree := by
  have hr := degree_modByMonic_lt f hq
  rw [degree_eq_natDegree hq.ne_zero] at hr
  refine ⟨?_,hr⟩
  by_cases hd : f /ₘ Q = 0
  · simp [hd]
  have hl : (Q * (f /ₘ Q)).degree < ↑n := by
    have he := eq_sub_of_add_eq' (modByMonic_add_div f Q)
    rw [he]
    exact (degree_sub_le _ _).trans_lt (max_lt hf (hr.trans_le (WithBot.coe_le_coe.mpr hn)))
  rw [degree_eq_natDegree (mul_ne_zero hq.ne_zero hd),natDegree_mul hq.ne_zero hd] at hl
  rw [degree_eq_natDegree hd]
  have hh : Q.natDegree+(f /ₘ Q).natDegree < n := WithBot.coe_lt_coe.mp hl
  have h : (f /ₘ Q).natDegree < n-Q.natDegree := by omega
  exact WithBot.coe_lt_coe.mpr h

theorem foliate {Q : F[X]} (hq : Q.Monic) {n : ℕ} (hn : Q.natDegree ≤ n)
    {M : Type*} [AddCommMonoid M] (g : F[X] → M) :
    (∑ f ∈ ball F n, g f) = ∑ y ∈ ball F Q.natDegree,
      ∑ z ∈ ball F (n-Q.natDegree), g (Q*z+y) := by
  rw [← sum_product' (f:=fun y z => g (Q*z+y))]
  apply sum_bij' (fun f _ => (f %ₘ Q,f /ₘ Q)) (fun p _ => Q*p.2+p.1)
  · intro f hf
    obtain ⟨hu,hb⟩ := div_bounds hq hn (mem_ball.mp hf)
    exact mem_product.mpr ⟨mem_ball.mpr hb,mem_ball.mpr hu⟩
  · intro p hp
    obtain ⟨hb,hu⟩ := mem_product.mp hp
    exact mem_ball.mpr (deg_reassemble hq hn (mem_ball.mp hu) (mem_ball.mp hb))
  · intro f _
    exact (add_comm _ _).trans (modByMonic_add_div _ _)
  · intro p hp
    have hr := mem_ball.mp (mem_product.mp hp).1
    rw [← degree_eq_natDegree hq.ne_zero] at hr
    have h := div_modByMonic_unique p.2 p.1 hq ⟨add_comm _ _,hr⟩
    exact Prod.ext h.2 h.1
  · intro f _
    exact congrArg g ((add_comm _ _).trans (modByMonic_add_div _ _)).symm

def rectangle (F : Type*) [Field F] [Fintype F] (l : ι → ℕ) :=
  Fintype.piFinset (fun i => ball F (l i))

theorem decompose_rectangle {Q : F[X]} (hq : Q.Monic) (r : ι → ℕ) (n : ℕ)
    (hn : ∀ i, Q.natDegree ≤ r i*n) (g : (ι → F[X]) → ℂ) :
    (∑ f ∈ rectangle F (fun i => r i*n), g f) =
    ∑ u ∈ scaledBox Q r n, ∑ b ∈ rectangle F (fun _ : ι => Q.natDegree), g (scaleBy Q u+b) := by
  rw [← sum_product' (f:=fun u b => g (scaleBy Q u+b))]
  refine sum_bij' (fun f _ => ((fun i => f i /ₘ Q),(fun i => f i %ₘ Q)))
    (fun p _ => scaleBy Q p.1 + p.2) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    have hd (i) := div_bounds hq (hn i) (mem_ball.mp (Fintype.mem_piFinset.mp hf i))
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => mem_ball.mpr (hd i).1),
      Fintype.mem_piFinset.mpr (fun i => mem_ball.mpr (hd i).2)⟩
  · intro p hp
    obtain ⟨hu,hb⟩ := mem_product.mp hp
    exact Fintype.mem_piFinset.mpr fun i => mem_ball.mpr (deg_reassemble hq (hn i)
      (mem_ball.mp (Fintype.mem_piFinset.mp hu i)) (mem_ball.mp (Fintype.mem_piFinset.mp hb i)))
  · intro f _
    exact _root_.funext fun i => (add_comm _ _).trans (modByMonic_add_div _ _)
  · intro p hp
    have hd (i) : ((scaleBy Q p.1+p.2) i) /ₘ Q = p.1 i ∧
        ((scaleBy Q p.1+p.2) i) %ₘ Q = p.2 i := by
      have hr := mem_ball.mp (Fintype.mem_piFinset.mp (mem_product.mp hp).2 i)
      rw [← degree_eq_natDegree hq.ne_zero] at hr
      exact div_modByMonic_unique _ _ hq ⟨add_comm _ _,hr⟩
    exact Prod.ext (_root_.funext fun i => (hd i).1) (_root_.funext fun i => (hd i).2)
  · intro f _
    exact congrArg g (_root_.funext fun i => ((add_comm _ _).trans (modByMonic_add_div _ _)).symm)

def physical (l : ι → ℕ) (K g : (ι → F[X]) → ℂ) (x : ι → F[X]) :=
  (Fintype.card F : ℂ)⁻¹ ^ (∑ i, l i) * ∑ a ∈ rectangle F l, K a * g (x+a)

def KernelPeriodic (Q : F[X]) (K : (ι → F[X]) → ℂ) :=
  ∀ u a, K (scaleBy Q u+a) = K a

theorem large_factor {Q : F[X]} (hq : Q.Monic) (r : ι → ℕ) (n : ℕ)
    (hn : ∀ i, Q.natDegree ≤ r i*n) {K : (ι → F[X]) → ℂ} (hk : KernelPeriodic Q K)
    (g : (ι → F[X]) → ℂ) :
    physical (fun i => r i*n) K g =
    linearAvg Q r (physical (fun _ => Q.natDegree) K g) n := by
  funext x
  unfold physical linearAvg
  rw [decompose_rectangle hq r n hn,← mul_sum,← mul_assoc,← pow_add,← sum_add_distrib]
  unfold KernelPeriodic at hk
  simp only [Nat.sub_add_cancel (hn _),hk,add_assoc]


def loss (N R : ℕ) : ℝ≥0∞ := ((Nat.clog 2 (R^4-N)+1:ℕ) : ℝ≥0∞)^2 + 16

/-- The large scales followed by the small/large split of Proposition 9.3.
The hypotheses are the physical formula, periodicity, monotone projection
identities, and the Plancherel contraction for the fixed convolution. -/
theorem Dmax_of_physical {r : ι → ℕ} (hr : ∀ i, 0 < r i)
    {Q : F[X]} (hq : Q.Monic) {K : (ι → F[X]) → ℂ} (hk : KernelPeriodic Q K)
    {D : ℕ → ((ι → F[X]) → ℂ) → (ι → F[X]) → ℂ} {N : ℕ}
    (hd : ∀ n, N ≤ n → ∀ g, D n g = physical (fun i => r i*n) K g)
    (hp : Projections D N)
    (hg₀ : ∀ g, HasFiniteSupport g → mass (physical (fun _ => Q.natDegree) K g) ≤ mass g) :
    Dmax D N (loss N Q.natDegree) := by
  intro g hg
  let T := Q.natDegree^4
  let G := physical (fun _ => Q.natDegree) K g
  have hl : ∑' x, peak D (max N T) g x ≤ 16 * mass g := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hg₀ g hg) (by positivity))
    apply le_trans _ (linear_maximal hq.ne_zero r (max N T) G)
    refine ENNReal.tsum_le_tsum fun x => iSup₂_le fun n hn => ?_
    have h₁ : Q.natDegree ≤ T := Nat.le_self_pow (by decide) _
    have h₂ (i) : Q.natDegree ≤ r i * n :=
      (h₁.trans ((le_max_right _ _).trans hn)).trans (Nat.le_mul_of_pos_left _ (hr i))
    apply le_iSup₂_of_le n hn
    rw [hd _ ((le_max_left _ _).trans hn),large_factor hq r n h₂ hk]
  have hs := small_scales hp hg T
  unfold loss
  rw [add_mul]
  apply le_trans _ (add_le_add hs hl)
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => iSup₂_le fun n hn => ?_
  rcases lt_or_ge n T with h|h
  · apply le_trans _ le_self_add
    exact le_iSup₂_of_le n ⟨hn,h⟩ le_rfl
  · apply le_trans _ le_add_self
    exact le_iSup₂_of_le n (max_le hn h) le_rfl

end FunctionFieldBourgain
