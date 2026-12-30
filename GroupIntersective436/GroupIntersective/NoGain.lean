import GroupIntersective.Quiet

/-! Uniform block lengths for the two alternatives of Lemma 5.4.
If the proposed minimum length is below one the blocks are singletons.
The signed mass on [X] is nonnegative, including for nonintegral X. -/
noncomputable section
open Real Finset GroupIntersective.Sieve
namespace GroupIntersective

def minLength (s : ℕ) (X ξ η : ℝ) :=
  (1/1024)*η*X / ((s:ℝ) * max 1 (|ξ| * X))

theorem minLength_pos {s : ℕ} (hs : 0 < s) {X ξ η : ℝ} (hx : 0 < X)
    (hη : 0 < η) : 0 < minLength s X ξ η := by unfold minLength; positivity

theorem minLength_le {s : ℕ} [NeZero s] {X ξ η : ℝ} (hx : 0 < X)
    (hη : 0 < η) (hη' : η < 1) (b : ZMod s) (hb : (fiber (box X) b).Nonempty) :
    ⌈minLength s X ξ η⌉₊ ≤ (fiber (box X) b).card := by
  rw [Nat.ceil_le]
  have hs : 0 < s := NeZero.pos _
  have hcard : 1 ≤ ((fiber (box X) b).card:ℝ) := by exact_mod_cast card_pos.mpr hb
  have hh := (abs_le.mp (residue_count hs b hx.le)).1
  rw [← box_spanI,sub_zero] at hh
  have hh' : X/s ≤ ((fiber (box X) b).card:ℝ)+1 := by unfold fiber; linarith
  calc
    _ ≤ (1/1024)*η*X / (s*1:ℝ) := div_le_div_of_nonneg_left
        (by positivity) (by positivity) (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    _ = (1/1024)*η*(X/s) := by ring
    _ ≤ 1/2 * (((fiber (box X) b).card:ℝ)+1) := mul_le_mul (by linarith)
        hh' (by positivity) (by positivity)
    _ ≤ _ := by linarith

theorem block_phase {s : ℕ} (hs : 0 < s) {X ξ η : ℝ}
    (hx : 0 < X) (hη : 0 < η) (x : ℤ) {n : ℕ}
    (hn : n < 2*⌈minLength s X ξ η⌉₊) :
    ∃ r : ℝ, ∀ y ∈ block x s n, 8*|-(y:ℝ)*ξ-r| ≤ η/32 := by
  let m := minLength s X ξ η
  let T := max 1 (|ξ| * X)
  have ht : 0 < T := one_pos.trans_le (le_max_left _ _)
  have hm : 0 < m := minLength_pos hs hx hη
  refine ⟨-((x:ℝ)+s)*ξ,?_⟩
  intro y hy
  obtain ⟨i,⟨hi,hi'⟩,rfl⟩ := mem_block.mp hy
  have hu : (i:ℝ)-1 ≤ 2*m := by
    have he : i+1 ≤ 2*(⌈m⌉₊:ℤ) := by unfold m; omega
    have he' : (i:ℝ)+1 ≤ 2*⌈m⌉₊ := by exact_mod_cast he
    linarith [Nat.ceil_lt_add_one hm.le]
  have hl : 0 ≤ (i:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hi)
  push_cast
  rw [show -((x:ℝ)+s*i)*ξ - -((x:ℝ)+s)*ξ = -((i-1:ℝ)*s*ξ) by ring,
    abs_neg,abs_mul,abs_of_nonneg (mul_nonneg hl (by positivity))]
  have hξ : |ξ| ≤ T/X := (le_div_iff₀ hx).mpr (le_max_right _ _)
  calc
    _ ≤ 8*(2*m*s*(T/X)) := by gcongr
    _ = η/64 := by
      change 8*(2*((1/1024)*η*X/((s:ℝ)*T))*s*(T/X)) = _
      field_simp
      ring
    _ ≤ _ := by linarith

def HasGain (A : Finset ℤ) (s : ℕ) (X ξ η : ℝ) : Prop :=
  ∃ (x : ℤ) (n : ℕ), 0 < n ∧ Progression X x s n ∧ minLength s X ξ η ≤ n ∧
      (1+η/20)*density A X ≤ density (pullback A x s n) n

theorem no_gain {s : ℕ} [NeZero s] {A : Finset ℤ} {X ξ η : ℝ}
    (hx : 0 < X) (hη : 0 < η) (hη' : η < 1) (hg : ¬HasGain A s X ξ η)
    (b : ZMod s) : quiet A X ξ η (fiber (box X) b) := by
  by_cases hb : (fiber (box X) b).Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hb,quiet_iff]; simp [fourierSum]
  have hs : 0 < s := NeZero.pos _
  let M := ⌈minLength s X ξ η⌉₊
  have hm : 0 < M := Nat.ceil_pos.mpr (minLength_pos hs hx hη)
  have hsize : M ≤ (fiber (box X) b).card := minLength_le hx hη hη' b hb
  have hsub : fiber (box X) b ⊆ box X := filter_subset _ _
  obtain ⟨x,he⟩ := fiber_block b hx.le
  rw [he] at hsub ⊢
  refine block_induction hs hm (fun _ _ => quiet_union) ?_ x _ hsize hsub
  intro z n hn h2 hn'
  have hn0 := hm.trans_le hn
  have hp : Progression X z s n := fun i hi => hn' (mem_image.mpr ⟨i,hi,rfl⟩)
  have hlen : minLength s X ξ η ≤ n := Nat.ceil_le.mp hn
  have hl : density (pullback A z s n) n < (1+η/20)*density A X :=
    lt_of_not_ge fun h => hg ⟨z,n,hn0,hp,hlen,h⟩
  obtain ⟨r,hr⟩ := block_phase hs hx hη z h2
  apply quiet_small hx hη hη' _ hr
  rw [block_card z hs,block_pullback A z hs]
  exact (div_le_iff₀ (by positivity)).mp hl.le

end GroupIntersective
