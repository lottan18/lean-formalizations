import SchurLike.RefinedWeights

/-! The deletion and expansion alternatives for the new weights.
In a minimal counterexample the deletion inequality gives expansion.
We telescope backwards from level m and sum the resulting bound over
the colors incident to v. -/
noncomputable section
open Finset
open scoped Classical
namespace SchurLike.Refined
variable {r N m d : ℕ} (φ : ℕ → Fin r) {H U : Finset ℕ} {v : ℕ} {c : Fin r}

def Minimal (m : ℕ) (H : Finset ℕ) :=
  1 < total φ m H H ∧ ∀ K ⊂ H, total φ m K K ≤ 1

theorem delete (h : Minimal φ m H) (hU : U ⊆ H)
    (hind : Independent φ c U) (hc : ∀ x ∈ U, c ∈ colors φ H x)
    (hd : ∀ x ∈ H, d ≤ degree φ H x) :
    cost m d * total φ m H U ≤ 1 ∧
    (cost m d - 1) * total φ m H U ≤ total φ m H (neighbors φ H c U) := by
  rcases U.eq_empty_or_nonempty with rfl|hne
  · simp [total,neighbors]
  let B := neighbors φ H c U
  let K := H \ B
  have hb : B ⊆ H := filter_subset _ _
  have hk : K ⊆ H := sdiff_subset
  have hs : U ⊆ K := by
    intro x hx
    refine mem_sdiff.mpr ⟨hU hx,?_⟩
    intro h
    obtain ⟨_,y,hy,he⟩ := mem_filter.mp h
    exact hind y hy x hx he
  have lost (x : ℕ) (hx : x ∈ U) : c ∉ colors φ K x := by
    intro h
    obtain ⟨y,hy,he⟩ := (mem_colors φ).mp h
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hk hy,x,hx,he⟩)
  have ht : total φ m K K ≤ 1 := by
    apply h.2 K
    obtain ⟨x,hx⟩ := hne
    exact ⟨hk,fun h' => lost x hx (colors_subset φ h' (hc x hx))⟩
  have gain : cost m d * total φ m H U ≤ total φ m K U := by
    rw [total,total,mul_sum]
    apply sum_le_sum
    intro x hx
    exact w_gain m (card_lt_card ⟨colors_subset φ hk,fun h => lost x hx (h (hc x hx))⟩)
      (hd x (hU hx))
  refine ⟨gain.trans ((total_mono φ m K hs).trans ht),?_⟩
  have rest : total φ m H (K \ U) ≤ total φ m K (K \ U) :=
    sum_le_sum fun x _ => w_anti m (card_le_card (colors_subset φ hk))
  have h1 : total φ m H H = total φ m H K + total φ m H B := (sum_sdiff hb).symm
  have h2 (J : Finset ℕ) : total φ m J K = total φ m J (K \ U) + total φ m J U :=
    (sum_sdiff hs).symm
  change _ ≤ total φ m H B
  linarith only [h.1,gain,rest,h1,h2 H,h2 K,ht]

/-- At degree one or two we only use the triangle-free neighborhood,
without any splitting into forward and backward steps. -/
theorem triangle_bound (hH : H ⊆ Icc 1 (N+1)) (hv : v ∈ H) (hm : 1 ≤ m)
    (hf : ¬ Solution φ N m) (h : Minimal φ m H) (c : Fin r)
    (hd : ∀ x ∈ H, d ≤ degree φ H x) :
    cost m d * total φ m H (neighbors φ H c {v}) ≤ 1 :=
  (mul_le_mul_of_nonneg_left (total_mono φ m H (first_layer φ)) (cost_pos _ _).le).trans
    (delete φ h (layer_subset φ) (independent φ hH hv hf hm)
      (layer_color φ hv le_rfl) hd).1

/-- At every later step the factor of two from Lemma 3 cancels the
factor of two in the expansion. -/
theorem telescope (hH : H ⊆ Icc 1 (N+1)) (hv : v ∈ H)
    (hf : ¬ Solution φ N m) (h : Minimal φ m H) (c : Fin r)
    (hd : ∀ x ∈ H, d ≤ degree φ H x) (hd' : 3 ≤ d)
    (n i : ℕ) (hi : 1 ≤ i) (he : i+n = m) (j : ℕ) :
    root m d ^ n * (cost m d * total φ m H (layer φ H v c i j)) ≤ 1 := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero,one_mul]
    exact (delete φ h (layer_subset φ) (independent φ hH hv hf (by omega))
      (layer_color φ hv hi) hd).1
  | succ n ih =>
    let Y := layer φ H v c i j
    let U := layer φ H v c (i+1) j
    let V := layer φ H v c (i+1) (j+1)
    have hg : (cost m d - 1) * total φ m H Y ≤ total φ m H (neighbors φ H c Y) :=
      (delete φ h (layer_subset φ) (independent φ hH hv hf (by omega))
        (layer_color φ hv hi) hd).2
    rw [cost_eq m hd',add_sub_cancel_left] at hg
    have hstep := hg.trans ((total_mono φ m H (next_layer φ)).trans (total_union φ m H U V))
    have hr := root_ge_one m (by omega : 2 ≤ d)
    have hmul := mul_le_mul_of_nonneg_left hstep
      (mul_nonneg (pow_nonneg (show 0 ≤ root m d by linarith) n) (cost_pos m d).le)
    have hU : root m d ^ n * (cost m d * total φ m H U) ≤ 1 :=
      ih (i+1) (by omega) (by omega) j
    have hV : root m d ^ n * (cost m d * total φ m H V) ≤ 1 :=
      ih (i+1) (by omega) (by omega) (j+1)
    change root m d ^ (n+1) * (cost m d * total φ m H Y) ≤ 1
    rw [pow_succ]
    linarith only [hmul,hU,hV]

/-- There are m−1 splits in the telescope, starting with the entire
first neighborhood. This is the saving in the final remark. -/
theorem neighborhood_bound (hH : H ⊆ Icc 1 (N+1)) (hv : v ∈ H) (hm : 1 ≤ m)
    (hf : ¬ Solution φ N m) (h : Minimal φ m H) (c : Fin r)
    (hd : ∀ x ∈ H, d ≤ degree φ H x) (hd' : 3 ≤ d) :
    (d:ℝ) * (cost m d * total φ m H (neighbors φ H c {v})) ≤ 2 * root m d := by
  have ht := telescope φ hH hv hf h c hd hd' (m-1) 1 le_rfl (by omega) 0
  have hr : 0 ≤ root m d := le_trans zero_le_one (root_ge_one m (by omega))
  have hg := mul_le_mul_of_nonneg_left ht hr
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hm,root_pow hm,mul_one] at hg
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (total_mono φ m H (first_layer φ (v:=v) (c:=c)))
      (cost_pos m d).le) (by positivity : 0 ≤ (d:ℝ)))
  linarith only [hg]

end SchurLike.Refined
