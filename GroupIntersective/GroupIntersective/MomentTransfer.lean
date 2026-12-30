import GroupIntersective.Majorant

/-! The interval-to-product moment comparison in Green–Sawhney. In the
2m-th moment a monomial meets at most 2md coordinates in addition to
the pinned ones, irrespective of the total size of the product. -/
noncomputable section
open Finset
open scoped Classical
namespace GroupIntersective.GS

def level (H : Finset ℤ) (g : ℤ → ℂ) (Q : Finset ℕ) (d : ℕ) :=
  block (layer H g d) Q ∅

variable {S Q : Finset ℕ} {H : Finset ℤ} {g : ℤ → ℂ} {T X β : ℝ} {d m : ℕ}

theorem level_sum (H : Finset ℤ) (g : ℤ → ℂ) (Q : Finset ℕ) (d : ℕ) (x : Point) :
    level H g Q d x = ∑ U ∈ Q.powersetCard d, raw H g U x := by
  have hu : Q.powersetCard d = Q.powerset.filter (fun S => S.card = d) := by
    ext S; simp
  simp only [level,block,layer,union_empty,hu,sum_filter]

theorem level_local (H : Finset ℤ) (g : ℤ → ℂ) (d : ℕ) {x y : Point} (h : ∀ i ∈ Q, x i = y i) :
    level H g Q d x = level H g Q d y := by
  rw [level_sum,level_sum]
  refine sum_congr rfl fun U hu => ?_
  simp only [raw,kernel_local U _ (x := x) (y := y)
    (fun i hi => h i ((mem_powersetCard.mp hu).1 hi))]

theorem card_subsets (d : ℕ) (hT : 1 ≤ T)
    (hp : ∀ i ∈ Q, 0 < i) (ht : ∀ i ∈ Q, (i:ℝ) ≤ T) :
    ((Q.powersetCard d).card:ℝ) ≤ T^d := by
  have h : Q ⊆ Icc 1 ⌊T⌋₊ := fun i hi => mem_Icc.mpr ⟨hp i hi,Nat.le_floor (ht i hi)⟩
  have hq : (Q.card:ℝ) ≤ T := by
    have hu := card_le_card h
    rw [Nat.card_Icc] at hu
    exact (Nat.cast_le.mpr (show Q.card ≤ ⌊T⌋₊ by omega)).trans (Nat.floor_le (by linarith))
  rw [card_powersetCard]
  exact (Nat.cast_le.mpr (Nat.choose_le_pow Q.card d)).trans
    (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) hq _)

def cost (Q : Finset ℕ) (d : ℕ) (T β : ℝ) :=
  ∑ _U ∈ Q.powersetCard d, β * T^d

theorem level_cost (d : ℕ) (hT : 1 ≤ T)
    (hp : ∀ i ∈ Q, 0 < i) (ht : ∀ i ∈ Q, (i:ℝ) ≤ T)
    (hg : ∑ n ∈ H, ‖g n‖ ≤ β) (S : Finset ℕ) :
    Expansion (S ∪ Q) d (cost Q d T β) (level H g Q d) := by
  rw [show level H g Q d = fun x => ∑ U ∈ Q.powersetCard d, raw H g U x
    from funext (level_sum H g Q d)]
  refine Expansion.add (g := raw H g) (M := fun _ => β*T^d) _ ?_
  intro U hu
  obtain ⟨hu,hc⟩ := mem_powersetCard.mp hu
  refine Expansion.atom (hu.trans subset_union_right) hc.le ?_ ?_
  · intro x y h
    simp only [raw,kernel_local U _ h]
  · intro x
    exact (raw_norm H g (fun i hi => hp i (hu hi)) x).trans
      (mul_le_mul hg (modulus_le hT (fun i hi => ht i (hu hi)) hc.le)
        (by positivity) ((sum_nonneg fun _ _ => norm_nonneg _).trans hg))

theorem cost_bound (hT : 1 ≤ T) (hp : ∀ i ∈ Q, 0 < i) (ht : ∀ i ∈ Q, (i:ℝ) ≤ T)
    (hb : 0 < β) (hsize : T^(2*S.card+6*d*m) ≤ X) :
    T^(S.card+d*(2*m)) * ((2*T)^S.card * (cost Q d T β)^(2*m)) ≤ X * (2^S.card*β^(2*m)) := by
  have ht' : 0 < T := by linarith
  rw [cost,sum_const,nsmul_eq_mul]
  calc
    _ ≤ T^(S.card+d*(2*m)) * ((2*T)^S.card * ((T^d)*(β*T^d))^(2*m)) := by
      gcongr
      exact card_subsets _ hT hp ht
    _ = T^(2*S.card+6*d*m) * (2^S.card * β^(2*m)) := by
      simp only [mul_pow,←pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsize (by positivity)

theorem transfer (hX : 0 < X) (hT : 1 ≤ T)
    (hp : ∀ i ∈ S ∪ Q, 0 < i) (hc : (↑(S ∪ Q) : Set ℕ).Pairwise Nat.Coprime)
    (ht : ∀ i ∈ S ∪ Q, (i:ℝ) ≤ T) (hd : Disjoint S Q)
    {z : Point} (hz : ∀ i ∈ S, z i < i)
    (hb : 0 < β) (hsize : T^(2*S.card+6*d*m) ≤ X)
    (hg : ∑ n ∈ box X, ‖g n‖ ≤ β)
    (hu : ∀ n ∈ box X, ‖g n‖ ≤ majorant S z (residues n) / X) :
    (∑ n ∈ box X, ‖g n‖ * ‖level (box X) g Q d (residues n)‖^(2*m)) ≤
      2^S.card * (avg Q (fun x => ‖level (box X) g Q d x‖^(2*m)) + β^(2*m)) := by
  let f := level (box X) g Q d
  have hp' : ∀ i ∈ Q, 0 < i := fun i hi => hp i (mem_union_right _ hi)
  have ht' : ∀ i ∈ Q, (i:ℝ) ≤ T := fun i hi => ht i (mem_union_right _ hi)
  have hw := majorant_cost (subset_union_left (s₂ := Q)) hT
    (S := S) (fun i hi => ht i (mem_union_left _ hi)) z
  have hf := (hw.mul ((level_cost d hT hp' ht' hg S).even m)).compare hX.le hT hp hc ht
  simp only [←Complex.ofReal_mul,Complex.ofReal_re] at hf
  have he := avg_majorant_mul (fun i hi => hp i (mem_union_left _ hi)) hz hd
    (g := fun x => ‖f x‖^(2*m)) (fun x y h => by rw [show f x=f y from level_local _ _ _ h])
  unfold f at he
  rw [he] at hf
  refine le_trans (sum_le_sum fun n hn => mul_le_mul_of_nonneg_right
    (hu n hn) (pow_nonneg (norm_nonneg (f (residues n))) (2*m))) ?_
  simp only [div_mul_eq_mul_div,←sum_div]
  apply (div_le_iff₀ hX).mpr
  refine hf.trans ((add_le_add le_rfl (cost_bound hT hp' ht' hb hsize)).trans ?_)
  exact le_of_eq (by ring)

end GroupIntersective.GS
