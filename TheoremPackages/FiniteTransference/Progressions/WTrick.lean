import Progressions.Boundary
open Finset Real
noncomputable section
namespace Progressions

def exponent (d : ℕ) (H : Finset ℕ) := H.card*d
def target (d : ℕ) (H : Finset ℕ) (η δ : ℝ) :=
  δ/2 * (η/20)^(exponent d H) / (residueCost H)^d

theorem target_pos {δ η : ℝ} (hd : 0 < δ) (he : 0 < η) (d : ℕ) (H : Finset ℕ) :
    0 < target d H η δ := by
  have h := zero_lt_one.trans_le (residueCost_one H)
  unfold target
  positivity

def volume (d k X : ℕ) := (X:ℝ)^d / log X ^ k

variable {d X W B N : ℕ} {A : Finset (Vec d)} {δ η ε : ℝ} {H S : Finset ℕ}

theorem residues_bound (d : ℕ) (H : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (hw : W = ∏ p ∈ S, p) :
    ((residues d H W).card:ℝ) ≤
      (residueCost H)^d * (W:ℝ)^d * ((W.totient:ℝ) / W)^(exponent d H) := by
  subst W
  rw [residues,Fintype.card_piFinset_const,Nat.cast_pow,exponent,pow_mul,
    ← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (residue_count H hs) _

theorem mass_budget (hd : 0 < δ) (he : 0 < η) (hx : 1 < X) (hw : 0 < W)
    (hn : N = X/W) (hl : log X ≤ 2 * log N)
    (hR : ((residues d H W).card:ℝ) ≤
      (residueCost H)^d * (W:ℝ)^d * ((W.totient:ℝ) / W)^(exponent d H)) :
    target d H η δ * N^d * (residues d H W).card ≤
      δ/2 * volume d (exponent d H) X * amplitude W N η (H.card*d) := by
  let k := exponent d H
  let t := (W.totient:ℝ)/W
  have hc := zero_lt_one.trans_le (residueCost_one H)
  have ht : 0 ≤ t := by unfold t; positivity
  have hx' : 0 < log X := log_pos (by exact_mod_cast hx)
  have hn' : 0 < log N := by linarith
  have hw' : (W:ℝ) * N ≤ X := by
    exact_mod_cast (show W*N ≤ X by rw [hn,mul_comm];exact Nat.div_mul_le_self X W)
  have heq : amplitude W N η (H.card*d) = (η/10 * t * log N)^k := by
    unfold amplitude scale
    congr 1
    unfold t
    ring
  have hi : η/20 * t ≤ η/10 * t * log N / log X := by
    rw [le_div_iff₀ hx']
    calc
      _ ≤ η/20 * t * (2*log N) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by ring
  calc
    _ ≤ target d H η δ * N^d * ((residueCost H)^d * (W:ℝ)^d * t^k) :=
      mul_le_mul_of_nonneg_left hR (mul_nonneg (target_pos hd he d H).le (by positivity))
    _ = δ/2 * ((W:ℝ)*N)^d * (η/20*t)^k := by
      unfold target
      rw [mul_pow,mul_pow (η/20)]
      change δ/2 * (η/20)^k / _ * _ * _ = _
      field_simp
    _ ≤ δ/2 * (X:ℝ)^d * (η/10*t*log N / log X)^k := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw' d)
        (by positivity)) (pow_le_pow_left₀ (by positivity) hi k) (by positivity) (by positivity)
    _ = _ := by
      rw [heq,volume,div_pow]
      change _ = δ/2 * ((X:ℝ)^d / log X ^ k) * _
      ring

/-- Equations (2.1)–(2.3) and (4.2)–(4.3). The scalar depends on d, the
tuple and the sieve exponent, independently of A and the ambient cutoff. -/
theorem w_trick [NeZero N] (hd : 0 < δ) (he : 0 < η) (hε : 0 < ε)
    (hx : 1 < X) (hw : 0 < W) (hn : N = X/W) (hN : 1 < N) (hb : 0 < B)
    (hW : (W:ℝ) ≤ (B:ℝ)^ε) (hl : log X ≤ 2 * log N)
    (hs : ∀ p ∈ S, Nat.Prime p) (hp : W = ∏ p ∈ S, p)
    (ha : OnSupport A H ε) (hi : inside A X)
    (hsize : δ * volume d (exponent d H) X ≤ A.card)
    (hedge : (edgeCost d X W B:ℝ) ≤ δ/2 * volume d (exponent d H) X) :
    ∃ b ∈ residues d H W, target d H η δ ≤
      mass (N:=N) (weight A W B b (amplitude W N η (H.card*d))) := by
  have hlow : δ/2 * volume d (exponent d H) X ≤ (interior A X W B).card := by
    have ht := (Nat.cast_le (α:=ℝ)).mpr (trim hi W B)
    rw [Nat.cast_add] at ht
    linarith
  have hmap := fun z hz => residue_of_interior (X:=X) ha hw hε hW (z:=z) hz
  have hR : (residues d H W).Nonempty := by
    have hlx : 0 < log X := log_pos (by exact_mod_cast hx)
    have hpos : (0:ℝ) < (interior A X W B).card :=
      lt_of_lt_of_le (by unfold volume; positivity) hlow
    obtain ⟨z,hz⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
    exact ⟨_,hmap z hz⟩
  obtain ⟨b,hb',h⟩ := fullFiber _ _ _ hmap hR
  refine ⟨b,hb',?_⟩
  have hp' : 0 < ((residues d H W).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hR)
  have hf := h.trans (Nat.cast_le.mpr (fiber_points A hw hn hb b))
  rw [inv_mul_le_iff₀ hp'] at hf
  have hbudget := mass_budget hd he hx hw hn hl (residues_bound d H hs hp)
  rw [weight_mass,le_div_iff₀ (by positivity : 0 < (N:ℝ)^d)]
  apply le_of_mul_le_mul_right _ hp'
  exact hbudget.trans ((mul_le_mul_of_nonneg_right (hlow.trans hf)
    (amplitude_pos hw hN he _).le).trans_eq (by ring))

end Progressions
