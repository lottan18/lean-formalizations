import GroupIntersective.LevelParameters
import GroupIntersective.Majorant

/-! Consequences of the failure of the dense-fiber alternative. We use
the arithmetic projection divided by X. For the empty restriction the
factor 2 comes from averaging the classes of any one modulus. -/
noncomputable section
open Finset Real
open scoped Classical
namespace GroupIntersective.GS

structure Flat (α X : ℝ) (Q : Finset ℕ) (f : ℤ → ℂ) : Prop where
  pos : 0 < α
  loss_ge : 128 ≤ loss α
  size : 1 ≤ X
  nonempty : Q.Nonempty
  positive : ∀ i ∈ Q, 0 < i
  small : ∀ i ∈ Q, (i:ℝ) ≤ lengthScale α X
  cop : (↑Q : Set ℕ).Pairwise Nat.Coprime
  bound : ∀ n ∈ box X, ‖f n‖ ≤ 1
  noDense : ∀ S ⊆ Q, 1 ≤ S.card → (S.card:ℝ) ≤ 2*loss α → ∀ r : ℤ,
    (∑ n ∈ arithmeticFiber X S r, ‖f n‖) / (arithmeticFiber X S r).card ≤ 2^S.card * α

def restricted (X : ℝ) (f : ℤ → ℂ) (S : Finset ℕ) (z : Point) (n : ℤ) :=
  f n / (X:ℂ) * (kernel S n z:ℂ)

variable {Q S : Finset ℕ} {f : ℤ → ℂ} {X α : ℝ} {z : Point}

theorem Flat.Xpos (h : Flat α X Q f) : 0 < X := zero_lt_one.trans_le h.size

theorem Flat.loss_pos (h : Flat α X Q f) : 0 < loss α := by linarith [h.loss_ge]

theorem Flat.sum_fiber (h : Flat α X Q f) (hs : S ⊆ Q)
    (hs' : 1 ≤ S.card) (hl : (S.card:ℝ) ≤ 2*loss α) (b : ZMod (modulus S)) :
    ∑ n ∈ fiber (box X) b, ‖f n‖ ≤ 2^S.card * α * (fiber (box X) b).card := by
  let : NeZero (modulus S) := ⟨(mod_pos fun i hi => h.positive i (hs hi)).ne'⟩
  have he : arithmeticFiber X S b.val = fiber (box X) b := by
    ext n
    simp [arithmeticFiber,fiber,←ZMod.intCast_eq_intCast_iff]
  have hu := h.noDense S hs hs' hl b.val
  rw [he] at hu
  rcases (fiber (box X) b).eq_empty_or_nonempty with hz|hz
  · simp [hz]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hz))).mp hu

theorem Flat.total (h : Flat α X Q f) :
    ∑ n ∈ box X, ‖f n‖ ≤ 2*α*X := by
  obtain ⟨q,hq⟩ := h.nonempty
  have hq' : 0 < q := h.positive q hq
  let : NeZero q := ⟨hq'.ne'⟩
  have hu := h.sum_fiber (singleton_subset_iff.mpr hq) (by simp)
    (by simp; linarith [h.loss_ge])
  rw [show modulus {q} = q by simp [modulus]] at hu
  simp only [card_singleton,pow_one] at hu
  rw [←fiber_sum _ q]
  refine (sum_le_sum (s := univ) (fun b _ => hu b)).trans ?_
  have ht : ∑ b : ZMod q, ((fiber (box X) b).card:ℝ) = ((box X).card:ℝ) := by
    simpa using fiber_sum (box X) q (fun _ => (1:ℝ))
  rw [←mul_sum,ht]
  exact mul_le_mul_of_nonneg_left (box_card_le h.Xpos.le) (by have := h.pos; positivity)

theorem Flat.pin_mass (h : Flat α X Q f) (hs : S ⊆ Q)
    (hl : (S.card:ℝ) ≤ 2*loss α) (hz : ∀ i ∈ S, z i < i) :
    (∑ n ∈ box X, ‖f n‖ * (∏ q ∈ S, pin q n z)) ≤ 2^S.card * (2*α*X) := by
  rcases S.eq_empty_or_nonempty with he|hne
  · simpa [he] using h.total
  have hp : ∀ i ∈ S, 0 < i := fun i hi => h.positive i (hs hi)
  have hm := mod_pos hp
  let : NeZero (modulus S) := ⟨hm.ne'⟩
  have hv : patch S 0 z ∈ grid S := mem_grid.mpr
    ⟨fun i hi => by simpa [patch,hi] using hz i hi,fun i hi => by simp [patch,hi]⟩
  have hc := h.cop.mono (show (↑S : Set ℕ) ⊆ ↑Q from hs)
  rw [←(grid_image hp hc).2] at hv
  obtain ⟨b,_,hb⟩ := mem_image.mp hv
  have he (n : ℤ) : (∀ q ∈ S, residues n q = z q) ↔ (n:ZMod (modulus S)) = b := by
    have hu : ∀ q ∈ S, residues b.val q = z q :=
      fun q hq => by simpa [pointOf,patch,hq] using congrFun hb q
    rw [←cast_val b, ZMod.intCast_eq_intCast_iff,all_mod hp hc]
    exact forall_congr' fun q => forall_congr' fun hq => by rw [hu q hq]
  simp only [pins,he,mul_ite,mul_zero,←sum_filter,←sum_mul]
  have hs' : (modulus S:ℝ) ≤ X :=
    (modulus_le (scale_ge h.size h.loss_pos) (fun i hi => h.small i (hs hi))
      (le_refl S.card)).trans (scale_pow h.size h.loss_pos (by linarith [h.loss_pos]))
  have hl' := (abs_le.mp (class_length h.Xpos.le hm b)).2
  have hk : ((fiber (box X) b).card:ℝ) * modulus S ≤ 2*X := by
    have u := mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ (modulus S:ℝ))
    rw [sub_mul,div_mul_cancel₀ _ (by positivity)] at u
    linarith
  refine (mul_le_mul_of_nonneg_right (h.sum_fiber hs (card_pos.mpr hne) hl b)
    (by positivity : 0 ≤ (modulus S:ℝ))).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hk (by have := h.pos; positivity : 0 ≤ (2:ℝ)^S.card*α)).trans ?_
  exact le_of_eq (by ring)

theorem restricted_norm (hX : 0 < X) (f : ℤ → ℂ) (S : Finset ℕ) (z : Point) (n : ℤ) :
    ‖restricted X f S z n‖ = ‖f n‖ * |kernel S n z| / X := by
  rw [restricted,norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hX,div_mul_eq_mul_div]

theorem Flat.restricted_le (h : Flat α X Q f) (S : Finset ℕ) (z : Point)
    (n : ℤ) (hn : n ∈ box X) :
    ‖restricted X f S z n‖ ≤ majorant S z (residues n) / X := by
  rw [restricted_norm h.Xpos]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) (h.bound n hn)).trans (kernel_majorant _ _ _)) h.Xpos.le

theorem Flat.restricted_sum (h : Flat α X Q f) (hs : S ⊆ Q)
    (hl : (S.card:ℝ) ≤ 2*loss α) (hz : ∀ i ∈ S, z i < i) :
    ∑ n ∈ box X, ‖restricted X f S z n‖ ≤ budget α S.card := by
  simp only [restricted_norm h.Xpos,←sum_div]
  apply (div_le_iff₀ h.Xpos).mpr
  refine le_trans (sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (kernel_majorant S z n)
    (norm_nonneg (f n))) ?_
  simp only [majorant_expand,mul_sum]
  rw [sum_comm]
  have hh (T) (ht : T ∈ S.powerset) := h.pin_mass ((mem_powerset.mp ht).trans hs)
    ((Nat.cast_le.mpr (card_le_card (mem_powerset.mp ht))).trans hl)
    (fun i hi => hz i (mem_powerset.mp ht hi))
  refine (sum_le_sum hh).trans ?_
  have he : ∑ T ∈ S.powerset, (2:ℝ)^T.card = 3^S.card := by
    simpa [show (2:ℝ)+1=3 by norm_num] using (prod_add (fun _ : ℕ => (2:ℝ)) (fun _ => 1) S).symm
  rw [←sum_mul,he,budget]
  exact le_of_eq (by ring)

end GroupIntersective.GS
