import FunctionFieldBourgain.ECRoots

/-! # Kuo–Liu–Zhao Lemma 2.1 for exponents on one axis -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Polynomial Finset
open scoped Classical
variable {I J T E : Type*} [Fintype I] [Fintype J] [Fintype T]
    [Field E] [Fintype E] {d : I → ℕ} {k : ℕ}

theorem singular_encode (hk : 0 < k) (hk' : ∀ i, d i ≤ k) (hd : ∀ i, 0 < d i)
    (hi : Function.Injective d) (hp : ∀ i, (d i:E) ≠ 0)
    (x : T → J → E) (hx : Function.Injective x)
    (hr : ∀ t, (derivativeMatrix d (x t)).rank < Fintype.card I) :
    Fintype.card T * (Fintype.card E - 1) ≤
      Fintype.card E ^ Fintype.card I * k ^ Fintype.card J := by
  have h (t) : ¬LinearIndependent E (derivativeMatrix d (x t)).row :=
    fun hh => (hr t).ne hh.rank_matrix
  choose c hc hc' using fun t => row_relation (h t)
  obtain ⟨label,hl⟩ := relation_code (E:=E) hk hk'
  let C (t : T × Eˣ) := fun i => (t.2:E) * c t.1 i
  let f (t : T × Eˣ) : (I → E) × (J → Fin k) :=
    (C t, fun j => label (C t) (x t.1 j))
  have hC (t : T × Eˣ) : relation d (C t) ≠ 0 := by
    apply relation_ne hd hi hp
    obtain ⟨i,hi'⟩ := Function.ne_iff.mp (hc t.1)
    exact fun he => mul_ne_zero (Units.ne_zero t.2) hi' (congrFun he i)
  have hf : Function.Injective f := by
    rintro ⟨u,a⟩ ⟨v,b⟩ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have huv : u = v := by
      apply hx
      funext j
      apply hl (C (u,a)) (hC _) _ _ (hc' u a j)
      · rw [h₁]
        exact hc' v b j
      · rw [h₁] at h₂
        rw [h₁]
        exact congrFun h₂ j
    subst v
    obtain ⟨i,hi'⟩ := Function.ne_iff.mp (hc u)
    exact Prod.ext rfl (Units.ext (mul_right_cancel₀ hi' (congrFun h₁ i)))
  have hh := Fintype.card_le_of_injective f hf
  rwa [Fintype.card_prod,Fintype.card_units,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fun,Fintype.card_fin] at hh

/-- The exponent r−1 in the active axis. The other axis, if present,
has no influence on the Jacobian and contributes exactly Q^v. -/
theorem lemma_2_1 (hk : 0 < k) (hk' : ∀ i, d i ≤ k) (hd : ∀ i, 0 < d i)
    (hi : Function.Injective d) (hp : ∀ i, (d i:E) ≠ 0)
    (x : T → J → E) (hx : Function.Injective x)
    (hr : ∀ t, (derivativeMatrix d (x t)).rank < Fintype.card I) :
    Fintype.card T ≤ 2*k^Fintype.card J * Fintype.card E^(Fintype.card I-1) := by
  have he := singular_encode hk hk' hd hi hp x hx hr
  let Q := Fintype.card E
  have hQ : 1 < Q := Fintype.one_lt_card
  have hq : Q ≤ 2*(Q-1) := by omega
  apply (mul_le_mul_iff_of_pos_right (Nat.zero_lt_of_lt hQ)).mp
  calc
    _ ≤ 2*(Fintype.card T*(Q-1)) := by
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ hq
    _ ≤ 2*(Q^Fintype.card I*k^Fintype.card J) := Nat.mul_le_mul_left _ he
    _ ≤ 2*(Q^(Fintype.card I-1+1)*k^Fintype.card J) := by
      gcongr
      · omega
      · omega
    _ = _ := by rw [pow_succ]; unfold Q; ring

end FunctionFieldBourgain.EC
