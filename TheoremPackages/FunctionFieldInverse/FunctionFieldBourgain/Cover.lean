import FunctionFieldBourgain.Basic

/-! Appendix A, the weak type (1,1) inequality. The boxes are cosets of
a nested family of finite additive subgroups. -/
noncomputable section
namespace FunctionFieldBourgain
open Finset
open scoped ENNReal Classical

structure NestedBoxes (G : Type*) [AddCommGroup G] where
  B : ℕ → Finset G
  zero : ∀ n, 0 ∈ B n
  sub : ∀ n, ∀ {u v}, u ∈ B n → v ∈ B n → u-v ∈ B n
  mono : Monotone B

namespace NestedBoxes
variable {G : Type*} [AddCommGroup G] (b : NestedBoxes G)

def coset (n : ℕ) (x : G) := (b.B n).image (x+·)

theorem self_coset (n : ℕ) (x : G) : x ∈ b.coset n x :=
  mem_image.mpr ⟨0,b.zero n,add_zero _⟩

theorem card_coset (n : ℕ) (x : G) : (b.coset n x).card = (b.B n).card :=
  card_image_of_injective _ (add_right_injective x)

theorem sum_coset (n : ℕ) (x : G) {M : Type*} [AddCommMonoid M] (g : G → M) :
    ∑ y ∈ b.coset n x, g y = ∑ a ∈ b.B n, g (x + a) :=
  sum_image (add_right_injective x).injOn

theorem nested {m n : ℕ} (h : m ≤ n) {x y z : G}
    (hx : z ∈ b.coset n x) (hy : z ∈ b.coset m y) : b.coset m y ⊆ b.coset n x := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,hv'⟩ := mem_image.mp hy
  have he : y-x = u-v := by rw [sub_eq_sub_iff_add_eq_add,add_comm u]; exact hv'
  have hxy : y-x ∈ b.B n := he ▸ b.sub n hu (b.mono h hv)
  intro w hw
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
  have hb := b.sub n hxy (b.sub n (b.zero n) (b.mono h ha))
  exact mem_image.mpr ⟨_,hb,by abel⟩

/-- Select a largest remaining scale and recurse outside its coset. -/
theorem greedy (s : Finset G) (ν : G → ℕ) :
    ∃ t : Finset G, t ⊆ s ∧ s ⊆ t.biUnion (fun x => b.coset (ν x) x) ∧
      (t : Set G).PairwiseDisjoint (fun x => b.coset (ν x) x) := by
  let U (x) := b.coset (ν x) x
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨∅,by simp⟩
    obtain ⟨x,hx,hmax⟩ := exists_max_image s ν hs
    have hsub : s \ U x ⊂ s := by
      refine ⟨sdiff_subset,fun h => ?_⟩
      exact (mem_sdiff.mp (h hx)).2 (b.self_coset _ _)
    obtain ⟨t,ht,hcover,hdisj⟩ := ih _ hsub
    refine ⟨insert x t,insert_subset hx (ht.trans sdiff_subset),?_,?_⟩
    · rw [biUnion_insert]
      intro a ha
      by_cases hu : a ∈ U x
      · exact mem_union_left _ hu
      exact mem_union_right _ (hcover (mem_sdiff.mpr ⟨ha,hu⟩))
    · have hd (a) (ha : a ∈ t) : Disjoint (U x) (U a) := by
        obtain ⟨has,hax⟩ := mem_sdiff.mp (ht ha)
        exact disjoint_left.mpr fun z hz hz' =>
          hax (b.nested (hmax _ has) hz hz' (b.self_coset _ _))
      intro a ha c hc hac
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hc with rfl|hc'
      · exact (hac rfl).elim
      · exact hd c hc'
      · exact (hd a ha').symm
      · exact hdisj ha' hc' hac

def avg (f : G → ℝ≥0∞) (n : ℕ) (x : G) :=
  (∑ y ∈ b.coset n x, f y) / (b.coset n x).card

def maximalAvg (H : ℕ) (f : G → ℝ≥0∞) (x : G) :=
  ⨆ n : ℕ, ⨆ _ : H ≤ n, b.avg f n x

theorem weak_finite (H : ℕ) (f : G → ℝ≥0∞) (α : ℝ≥0∞) (s : Finset G)
    (hs : ∀ x ∈ s, α < b.maximalAvg H f x) : α * s.card ≤ ∑' y, f y := by
  have he (x) (hx : x ∈ s) : ∃ n : ℕ, α * ↑(b.coset n x).card < ∑ y ∈ b.coset n x, f y := by
    obtain ⟨n,hn⟩ := lt_iSup_iff.mp (hs x hx)
    obtain ⟨_,hn'⟩ := lt_iSup_iff.mp hn
    have hc : ((b.coset n x).card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (card_pos.mpr ⟨x,b.self_coset _ _⟩).ne'
    exact ⟨n,(ENNReal.lt_div_iff_mul_lt (.inl hc) (.inl (by finiteness))).mp hn'⟩
  choose! ν hν using he
  obtain ⟨t,ht,hcover,hdisj⟩ := b.greedy s ν
  apply le_trans _ (ENNReal.sum_le_tsum (f:=f) (t.biUnion (fun x => b.coset (ν x) x)))
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hcover)) (by positivity))
  rw [card_biUnion hdisj,sum_biUnion hdisj,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun x hx => (hν _ (ht hx)).le

theorem weak (H : ℕ) (f : G → ℝ≥0∞) (α : ℝ≥0∞) :
    α * (∑' x, if α < b.maximalAvg H f x then (1:ℝ≥0∞) else 0) ≤ ∑' y, f y := by
  rw [ENNReal.tsum_eq_iSup_sum,ENNReal.mul_iSup]
  refine iSup_le fun s => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact b.weak_finite H f α _ fun x hx => (mem_filter.mp hx).2

end NestedBoxes
end FunctionFieldBourgain
