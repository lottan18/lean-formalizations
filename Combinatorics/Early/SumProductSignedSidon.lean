import Early.SumProductSignedRoot

/-! Lemma 2.4. We normalize to |r| > 1 as in the paper. Before
normalizing one must also exclude −1/2, since reversing three
successive terms with that ratio gives the −2 example. -/
open Finset
open scoped Pointwise
namespace Early.SumProduct

variable {r : ℚ} {a b c d : ℤ}

private theorem signed_pair_min (hr : 1 < |r|) (hn : r ≠ -2)
    (hab : a ≤ b) (hcd : c ≤ d) (he : r^a+r^b=r^c+r^d) : c ≤ a := by
  by_contra! hl
  have h := signed_ne hr
  have ht := (above_pow h hl).add (above_pow h (hl.trans_le hcd))
  rw [←he] at ht
  rcases hab.eq_or_lt with rfl|hab
  · by_cases h₂ : |r| = 2
    · have hr' := ((abs_eq (by norm_num : (0:ℚ)≤2)).mp h₂).resolve_right hn
      have h₁ : 1 < r := by rw [hr']; norm_num
      linarith [zpow_lt_zpow_right₀ h₁ hl,zpow_lt_zpow_right₀ h₁ (hl.trans_le hcd)]
    · rw [←two_mul] at ht
      exact ht.no_two hr h₂
  · have hu := ht.sub (above_pow h hab)
    rw [add_sub_cancel_right] at hu
    exact hu.no_one hr

theorem signed_pair_unique (hr : 1 < |r|) (hn : r ≠ -2) (hab : a ≤ b) (hcd : c ≤ d)
    (he : r^a+r^b=r^c+r^d) : a=c ∧ b=d := by
  have h := le_antisymm (signed_pair_min hr hn hcd hab he.symm)
    (signed_pair_min hr hn hab hcd he)
  subst c
  exact ⟨rfl,signed_inj hr (add_left_cancel he)⟩

theorem signed_pair (hr : 1 < |r|) (hn : r ≠ -2) (he : r^a+r^b=r^c+r^d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases le_total a b with hab|hab <;> rcases le_total c d with hcd|hcd
  · exact Or.inl (signed_pair_unique hr hn hab hcd he)
  · exact Or.inr (signed_pair_unique hr hn hab hcd (by linarith))
  · obtain ⟨h₁,h₂⟩ := signed_pair_unique hr hn hab hcd (by linarith)
    exact Or.inr ⟨h₂,h₁⟩
  · obtain ⟨h₁,h₂⟩ := signed_pair_unique hr hn hab hcd (by linarith)
    exact Or.inl ⟨h₂,h₁⟩

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x y R : K} {A : Finset K}

def orbit (x R : K) : Set K := {y | ∃ i : ℤ, y=x*R^i}

theorem signed_cast (hr : 1 < |r|) : 1 < |(r:K)| := by
  rw [←Rat.cast_abs]
  exact_mod_cast hr

theorem sidon_orbit (hr : 1 < |r|) (hn : r ≠ -2) (hx : x ≠ 0)
    (hs : ∀ a ∈ A, a ∈ orbit x (r:K)) : Sidon A := by
  intro a ha b hb c hc d hd he
  obtain ⟨i,rfl⟩ := hs a ha
  obtain ⟨j,rfl⟩ := hs b hb
  obtain ⟨k,rfl⟩ := hs c hc
  obtain ⟨l,rfl⟩ := hs d hd
  have h : r^i+r^j=r^k+r^l := by
    apply Rat.cast_injective (α:=K)
    push_cast
    apply mul_left_cancel₀ hx
    rwa [mul_add,mul_add]
  rcases signed_pair hr hn h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem lemma_2_4 (hr : r ≠ 0) (hn : r ≠ -2) (hi : r ≠ -1/2) (hx : x ≠ 0)
    (hs : ∀ a ∈ A, a ∈ orbit x (r:K)) : Sidon A := by
  rcases lt_trichotomy |r| 1 with h|h|h
  · have h₁ : 1 < |r⁻¹| := by rw [abs_inv]; exact (one_lt_inv₀ (abs_pos.mpr hr)).mpr h
    have h₂ : r⁻¹ ≠ -2 := by
      intro h₂
      apply hi
      rw [inv_eq_iff_eq_inv.mp h₂]
      norm_num
    apply sidon_orbit h₁ h₂ hx
    intro a ha
    obtain ⟨i,rfl⟩ := hs a ha
    exact ⟨-i,by rw [Rat.cast_inv,inv_zpow,zpow_neg,inv_inv]⟩
  · have h₁ : |(r:K)| = 1 := by rw [←Rat.cast_abs,h,Rat.cast_one]
    have h₂ (a : K) (ha : a ∈ A) : a=x ∨ a= -x := by
      obtain ⟨i,rfl⟩ := hs a ha
      apply abs_eq_abs.mp
      rw [abs_mul,abs_zpow_eq,h₁,one_zpow,mul_one]
    intro a ha b hb c hc d hd he
    rcases h₂ a ha with rfl|rfl <;> rcases h₂ b hb with rfl|rfl <;>
      rcases h₂ c hc with rfl|rfl <;> rcases h₂ d hd with rfl|rfl <;>
      first | left; constructor <;> linarith | right; constructor <;> linarith
  · exact sidon_orbit h hn hx hs

theorem reciprocal_example :
    let r := (-1/2:ℚ)
    1+r=r^2+r^2 ∧ 1 ≠ r^2 := by norm_num

end Early.SumProduct
