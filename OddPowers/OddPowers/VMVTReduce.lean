import OddPowers.VMVTProjection

/-! Rescaling in a single residue class, and the corresponding lower-degree
step for a pair of classes separated modulo p. -/
noncomputable section
open Finset
namespace OddPowers.VMVT


variable {Ω : Type} [Fintype Ω] {t : ℕ → ℕ} {w : Ω → ℝ} {f : ℕ → Ω → ℂ}
  {S T A B : Finset ℕ} {μ : ℕ → ℝ} {p d k l n m a b h H : ℕ} {E L : ℝ}


lemma Ball.subset (h : Ball p a t S) (ht : T ⊆ S) : Ball p a t T := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,fun i hi => hu i (ht hi)⟩

lemma Ball.reduce (h : Ball p a t S) (hb : b ≤ a) : Ball p b t S := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u % p^b,fun i hi => ?_⟩
  rw [← hu i hi,Nat.mod_mod_of_dvd _ (pow_dvd_pow p hb)]

lemma Ball.join (ho : Ball p a t S) (hc : Ball p h (digits t p a) S) :
    Ball p (a+h) t S := by
  obtain ⟨u,hu⟩ := ho
  obtain ⟨v,hv⟩ := hc
  refine ⟨(u + p^a*v) % p^(a+h),?_⟩
  intro i hi
  have hz : digits t p a i ≡ v [MOD p^h] := by
    rw [← hv i hi]
    exact (Nat.mod_modEq _ _).symm
  have hh := (hz.mul_left' (p^a)).add_left u
  rw [pow_add,←hu i hi]
  rw [←hu i hi,digits,Nat.mod_add_div] at hh
  exact hh

theorem rescale (hp : p.Prime) (hd : 1 ≤ d) (hdp : d < p) : Rescale p d := by
  intro Ω iΩ t w f S μ E H a ha haH hs hf hc
  refine ⟨digits t p a,?_,?_⟩
  · obtain ⟨u,hu⟩ := hc
    have he : d*(H-a)+d*a ≤ (0+1)*(d*H) := by
      rw [←Nat.left_distrib,Nat.sub_add_cancel haH]; simp
    have e := project (f:=f) (w:=w) (A:=S) (B:=∅) (H:=H) (v:=0) hp hdp
      (show d=d+0 by rfl) hd ha he (by simp) hu (by simp) (Or.inl rfl)
      (by simpa using hs) 0
    have heq : tilt w f ∅ 0 = w := by funext x; simp [tilt]
    rw [heq] at e
    exact e
  · intro T hT hT'
    apply hf T hT
    have ht := (hc.subset hT).join hT'
    rwa [Nat.add_sub_of_le haH] at ht

lemma apart_mod {u v : ℕ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hu : ∀ i ∈ A, t i % p^1 = u) (hv : ∀ i ∈ B, t i % p^b = v)
    (hb : 1 ≤ b) (sep : Apart p t A B) : (u : ZMod p) ≠ (v : ZMod p) := by
  obtain ⟨i,hi⟩ := hA
  obtain ⟨j,hj⟩ := hB
  intro e
  rw [←hu i hi,←hv j hj,pow_one] at e
  apply sep i hi j hj
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
  unfold Nat.ModEq at h
  rwa [Nat.mod_mod,Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega : b ≠ 0))] at h

lemma power_pos_of_le (hd : 1 ≤ d) : 0 < power d :=
  Nat.mul_pos hd (Nat.succ_pos _)

lemma power_strict {i j : ℕ} (h : i < j) : power i < power j :=
  lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos i)) (Nat.mul_le_mul_left _ (Nat.succ_le_succ h.le))

lemma restrict_mixed (hp : p.Prime) (hdp : d < p) (hl : 1 ≤ l) (hld : l < d)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hbH : b ≤ H)
    (hc : l*a ≤ (d-l+1)*b) (hlin : Linear p l (a-1) L)
    {N : ℝ} (hN : 0 ≤ N) (hL : 0 ≤ L) (hw : ∀ x, 0 ≤ w x)
    (hμ : ∀ i, 0 ≤ μ i) (hE : 0 ≤ E) (hr : Rich p d H t w f (A ∪ B))
    (hA : Ball p 1 t A) (hB : Ball p b t B) (sep : Apart p t A B)
    (hs : ∀ T ⊆ A, Ball p a t T →
      mix d l w f T B ≤ N * E * mass μ T ^ tri l * mass μ B ^ (tri d - tri l)) :
    mix d l w f A B ≤ (L*N)*E * mass μ A ^ tri l * mass μ B ^ (tri d - tri l) := by
  have hmB : 0 ≤ mass μ B := sum_nonneg fun i _ => hμ i
  have hmA : 0 ≤ mass μ A := sum_nonneg fun i _ => hμ i
  have hn : 0 ≤ (L*N)*E * mass μ A ^ tri l * mass μ B ^ (tri d - tri l) := by positivity
  rcases A.eq_empty_or_nonempty with rfl|hne
  · simpa [mix,signal,zero_pow (power_pos_of_le hl).ne'] using hn
  rcases B.eq_empty_or_nonempty with rfl|hne'
  · have hk : 0 < power d - power l := Nat.sub_pos_of_lt (power_strict hld)
    simpa [mix,signal,zero_pow hk.ne'] using hn
  obtain ⟨u,hu⟩ := hA
  obtain ⟨v,hv⟩ := hB
  have ha' : l*(a-1)+l*1 ≤ (d-l+1)*b := by
    rw [←Nat.left_distrib,Nat.sub_add_cancel ha]
    exact hc
  have hb' : (d-l+1)*b ≤ d*H := Nat.mul_le_mul (by omega) hbH
  have hR := project hp hdp (by omega : d = l + (d-l)) hl (by decide) ha' hb' hu hv
    (Or.inr (apart_mod hne hne' hu hv hb sep)) hr (power d - power l)
  let W := tilt w f B (power d - power l)
  let C := N * E * mass μ B ^ (tri d - tri l)
  have hW : ∀ x, 0 ≤ W x := fun x => mul_nonneg (hw x) (by positivity)
  have hC : 0 ≤ C := by unfold C; positivity
  have hb0 : Blocks p l (a-1) (digits t p 1) W f A μ C := by
    intro T hT ht
    have hg := (Ball.subset (show Ball p 1 t A from ⟨u,hu⟩) hT).join ht
    rw [Nat.add_sub_of_le ha] at hg
    have he := hs T hT hg
    rw [mix_eq] at he
    exact he.trans_eq (by unfold C; ring)
  rw [mix_eq]
  exact (hlin _ _ _ _ _ _ hW hμ hC hR hb0).trans_eq (by unfold C; ring)

end OddPowers.VMVT
end

