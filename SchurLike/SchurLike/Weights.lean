import SchurLike.Walk

/-! Equation (4), its monotonicity, and the gain from losing a color. -/
noncomputable section
open Finset Real
open scoped Classical
namespace SchurLike

def radical (m k : ℕ) := (k:ℝ)^((m:ℝ)⁻¹)
def factor (m k : ℕ) := 1+2*radical m k
def bound (m r : ℕ) := ∏ i ∈ range r, factor m (i+1)
def weightAt (m k : ℕ) := (bound m k)⁻¹

variable {m k d : ℕ}

@[simp] theorem radical_one (m : ℕ) : radical m 1 = 1 := by simp [radical]
theorem radical_mono (m : ℕ) : Monotone (radical m) := by
  intro a b h
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)

theorem radical_ge_one (m : ℕ) (hk : 1 ≤ k) : 1 ≤ radical m k :=
  (radical_one m).symm.le.trans (radical_mono m hk)

theorem radical_gt_one (hm : 0 < m) (hk : 1 < k) : 1 < radical m k :=
  Real.one_lt_rpow (by exact_mod_cast hk) (by positivity)

theorem radical_pow (hm : 0 < m) (k : ℕ) : radical m k ^ m = (k:ℝ) :=
  Real.rpow_inv_natCast_pow (by positivity) hm.ne'

theorem factor_pos (m k : ℕ) : 0 < factor m k := by unfold factor radical; positivity
theorem bound_pos (m r : ℕ) : 0 < bound m r := prod_pos fun _ _ => factor_pos _ _
theorem weightAt_pos (m k : ℕ) : 0 < weightAt m k := inv_pos.mpr (bound_pos _ _)
@[simp] theorem bound_zero (m : ℕ) : bound m 0 = 1 := by simp [bound]
@[simp] theorem bound_one (m : ℕ) : bound m 1 = 3 := by norm_num [bound,factor]

theorem bound_succ (m k : ℕ) : bound m (k+1) = bound m k * factor m (k+1) :=
  prod_range_succ _ _

theorem bound_mono (m : ℕ) : Monotone (bound m) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [bound_succ]
  exact le_mul_of_one_le_right (bound_pos _ _).le
    (le_add_of_nonneg_right (by unfold radical; positivity))

theorem weightAt_anti (m : ℕ) : Antitone (weightAt m) :=
  fun _ _ h => inv_anti₀ (bound_pos _ _) (bound_mono m h)

theorem weightAt_gain (m : ℕ) {e : ℕ} (he : e < k) (hd : d ≤ k) :
    factor m d * weightAt m k ≤ weightAt m e := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  apply le_trans _ (weightAt_anti m (show e ≤ a by omega))
  have hf : factor m d ≤ factor m (a+1) := by
    unfold factor; linarith [radical_mono m hd]
  apply (mul_le_mul_of_nonneg_right hf (weightAt_pos _ _).le).trans_eq
  rw [weightAt,bound_succ,weightAt]
  have := factor_pos m (a+1)
  field_simp

theorem degree_bound (m : ℕ) (hd : 1 ≤ d) :
    weightAt m d ≤ 1/(3*radical m d) := by
  have hr := radical_ge_one m hd
  have h : 3*radical m d ≤ bound m d := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    by_cases hk : k = 0
    · simp [hk]
    have hb := bound_mono m (show 1 ≤ k by omega)
    rw [bound_one] at hb
    rw [bound_succ,factor]
    nlinarith
  rw [weightAt,← one_div]
  exact one_div_le_one_div_of_le (by linarith) h

variable {r : ℕ} (φ : ℕ → Fin r)

def colors (H : Finset ℕ) (x : ℕ) : Finset (Fin r) :=
  univ.filter fun c => ∃ y ∈ H, edge φ c x y

def degree (H : Finset ℕ) (x : ℕ) := (colors φ H x).card
def weight (m : ℕ) (H : Finset ℕ) (x : ℕ) := weightAt m (degree φ H x)
def mass (m : ℕ) (H U : Finset ℕ) := ∑ x ∈ U, weight φ m H x

variable {H K U V : Finset ℕ} {x : ℕ} {c : Fin r}

theorem mem_colors : c ∈ colors φ H x ↔ ∃ y ∈ H, edge φ c x y := by simp [colors]

theorem weight_pos (m : ℕ) (H : Finset ℕ) (x : ℕ) : 0 < weight φ m H x := weightAt_pos _ _

theorem mass_mono (m : ℕ) (H : Finset ℕ) (h : U ⊆ V) : mass φ m H U ≤ mass φ m H V :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => (weight_pos φ _ _ _).le)

theorem mass_pos (m : ℕ) (H : Finset ℕ) (h : U.Nonempty) : 0 < mass φ m H U :=
  sum_pos (fun _ _ => weight_pos φ _ _ _) h

theorem mass_nonempty (h : 0 < mass φ m H U) : U.Nonempty := by
  by_contra! he
  simp [he,mass] at h

theorem colors_subset (h : K ⊆ H) : colors φ K x ⊆ colors φ H x := by
  intro c hc
  obtain ⟨y,hy,he⟩ := (mem_colors φ).mp hc
  exact (mem_colors φ).mpr ⟨y,h hy,he⟩

theorem weight_mono (h : K ⊆ H) (m x : ℕ) : weight φ m H x ≤ weight φ m K x :=
  weightAt_anti m (card_le_card (colors_subset φ h))

theorem color_gain (m : ℕ) (h : K ⊆ H) (hc : c ∈ colors φ H x)
    (hlose : c ∉ colors φ K x) (hd : d ≤ degree φ H x) :
    factor m d * weight φ m H x ≤ weight φ m K x := by
  apply weightAt_gain m _ hd
  exact card_lt_card ⟨colors_subset φ h,fun h => hlose (h hc)⟩

theorem mass_gain (m : ℕ) (h : K ⊆ H) (hf : Independent φ c K)
    (hc : ∀ x ∈ K, c ∈ colors φ H x) (hd : ∀ x ∈ K, d ≤ degree φ H x) :
    factor m d * mass φ m H K ≤ mass φ m K K := by
  rw [mass,mass,mul_sum]
  apply sum_le_sum
  intro x hx
  apply color_gain φ m h (hc x hx) _ (hd x hx)
  intro hh
  obtain ⟨y,hy,he⟩ := (mem_colors φ).mp hh
  exact hf x hx y hy he

end SchurLike
