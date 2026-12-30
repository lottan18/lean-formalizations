import Early.SumProductTriple

/-! Normalized equations from Lemma 3.5. The exceptional parameters
for (ii) include both ways to place the distinguished power in the
identities of SumProductCarry. In (iii) one must exclude the negative
orbit as well, since z = −1 and b = 0, c = a work for every a>0. -/
namespace Early.SumProduct

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {R z : K} {r : ℚ} {a b c d e f : ℤ}

def TypeI (R z : K) (a b c : ℤ) :=
  0≤a ∧ c≤b ∧ R^a+1=(R^b+R^c)*z

def TypeII (R z : K) (a b c : ℤ) :=
  0≤a ∧ R^a+1=R^b+R^c*z

def TypeIII (R z : K) (a b c : ℤ) :=
  0<a ∧ R^a-1=(R^b-R^c)*z

def AtMostOne (H : ℤ → ℤ → ℤ → Prop) :=
  ∀ ⦃a b c d e f⦄, H a b c → H d e f → a=d ∧ b=e ∧ c=f

def ExI (r : ℚ) (z : K) := r= -3 ∧ z ∈ orbit (-1) (r:K)

def ExII (r : ℚ) (z : K) :=
  (r= -3 ∧ (z ∈ orbit (-5/3) (r:K) ∨ z ∈ orbit (7/3) (r:K))) ∨
  (r= -3/2 ∧ (z ∈ orbit (14/9) (r:K) ∨ z ∈ orbit (1/6) (r:K)))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem off_orbit (hr : R ≠ 0) (hz : z ∉ orbit 1 R)
    (a b : ℤ) : R^a ≠ R^b*z := by
  intro he
  apply hz
  exact ⟨a-b,by rw [one_mul,zpow_sub₀ hr,he,mul_div_cancel_left₀ _ (zpow_ne_zero _ hr)]⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem TypeII.nontrivial (hr : R ≠ 0) (hz : z ∉ orbit 1 R)
    (h : TypeII R z a b c) : b ≠ a ∧ b ≠ 0 := by
  obtain ⟨_,he⟩ := h
  constructor
  · rintro rfl
    exact off_orbit hr hz 0 c (by rw [zpow_zero]; exact add_left_cancel he)
  · rintro rfl
    rw [zpow_zero] at he
    exact off_orbit hr hz a c (by rw [add_comm] at he; exact add_left_cancel he)

theorem TypeII.exception (hr : (r:K) ≠ 0) (h : TypeII (r:K) z 0 b c)
    (hb : b=1 ∨ b=2) (h₀ : r= -3 ∨ r= -3/2) : ExII r z := by
  have ht : z=(2-(r:K)^b)*(r:K)^(-c) := by
    have he := h.2
    rw [zpow_zero] at he
    rw [zpow_neg,←div_eq_mul_inv]
    apply (eq_div_iff (zpow_ne_zero _ hr)).mpr
    linarith
  have hu (v : K) (hv : 2-(r:K)^b=v*(r:K)) : z ∈ orbit v (r:K) := by
    refine ⟨1+(-c),?_⟩
    rw [ht,hv,zpow_add₀ hr,zpow_one,mul_assoc]
  rcases h₀ with h₀|h₀
  · left
    refine ⟨h₀,?_⟩
    rcases hb with rfl|rfl
    · left; apply hu; rw [h₀,zpow_one]; push_cast; ring
    · right; apply hu; rw [show (2:ℤ)=1+1 by decide,zpow_add₀ hr,zpow_one,h₀]
      push_cast; ring
  · right
    refine ⟨h₀,?_⟩
    rcases hb with rfl|rfl
    · left
      refine ⟨2+(-c),?_⟩
      rw [ht,zpow_add₀ hr,zpow_one,show (2:ℤ)=1+1 by decide,zpow_add₀ hr,zpow_one,h₀]
      push_cast; ring
    · right; apply hu; rw [show (2:ℤ)=1+1 by decide,zpow_add₀ hr,zpow_one,h₀]
      push_cast; ring

theorem lemma_3_5_ii (hr : 1 < |r|) (hn : |r|≠2)
    (hz : z ∉ orbit 1 (r:K)) (hx : ¬ ExII r z) : AtMostOne (TypeII (r:K) z) := by
  intro a b c d e f h₁ h₂
  have h₀ := signed_ne (signed_cast (K:=K) hr)
  obtain ⟨he₁,he₂⟩ := h₂.nontrivial h₀ hz
  have he : r^(e+c)+r^(a+f)+r^f=r^(b+f)+r^(d+c)+r^c := by
    apply Rat.cast_injective (α:=K)
    push_cast
    simp only [zpow_add₀ h₀]
    linear_combination (r:K)^f * h₁.2 - (r:K)^c * h₂.2
  rcases triple_cases hr hn he with ht|⟨h₃,h₄,h₅⟩|⟨h₃,h₄,h₅⟩
  · have hh : e+c=b+f := by omega
    rw [hh] at he
    have := signed_pair_unique hr (ne_neg_two hn)
      (show f≤a+f by have := h₁.1; omega) (show c≤d+c by have := h₂.1; omega) (by linarith)
    omega
  · have ha : a=0 := by omega
    subst a
    unfold Carry at h₅
    have hb : b=1 ∨ b=2 := by omega
    exact (hx (h₁.exception h₀ hb (by tauto))).elim
  · have hd : d=0 := by omega
    subst d
    unfold Carry at h₅
    have he' : e=1 ∨ e=2 := by omega
    exact (hx (h₂.exception h₀ he' (by tauto))).elim

end Early.SumProduct
