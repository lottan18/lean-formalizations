import GroupIntersective.Fundamental

/-! The unweighted interval calculation used in (A.3). -/
noncomputable section
open Finset
open scoped Classical
namespace GroupIntersective.Sieve

def spanI (v u : ℝ) : Finset ℤ := Ioc ⌊v⌋ ⌊u⌋

theorem mem_spanI {v u : ℝ} {n : ℤ} : n ∈ spanI v u ↔ v < (n:ℝ) ∧ (n:ℝ) ≤ u := by
  rw [spanI,mem_Ioc,Int.floor_lt,Int.le_floor]

theorem spanI_error {v u : ℝ} (h : v ≤ u) :
    |((spanI v u).card:ℝ) - (u-v)| ≤ 1 := by
  have hh : ((spanI v u).card:ℤ) = ⌊u⌋ - ⌊v⌋ := by
    rw [spanI,Int.card_Ioc,Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono h))]
  rw [← Int.cast_natCast,hh,Int.cast_sub,abs_le]
  constructor <;> linarith [Int.floor_le u,Int.floor_le v,Int.lt_floor_add_one u,Int.lt_floor_add_one v]

def scaledI (v u : ℝ) (q : ℕ) (b : ℤ) :=
  spanI ((v-b)/q) ((u-b)/q)

theorem mem_scaledI {q : ℕ} (hq : 0 < q) {b m : ℤ} {v u : ℝ} :
    m ∈ scaledI v u q b ↔ b + q*m ∈ spanI v u := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  rw [scaledI,mem_spanI,mem_spanI,div_lt_iff₀ hp,le_div_iff₀ hp]
  push_cast
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem card_congr_class (P : ℤ → Prop) {q : ℕ} (hq : 0 < q) (b : ℤ) (v u : ℝ) :
    ((spanI v u).filter fun n => P n ∧ n ≡ b [ZMOD (q:ℤ)]).card =
      ((scaledI v u q b).filter fun m => P (b + q*m)).card := by
  symm
  apply card_bij (fun m _ => b + (q:ℤ)*m)
  · intro m hm
    obtain ⟨hx,hp⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨(mem_scaledI hq).mp hx,hp,Int.modEq_iff_dvd.mpr ⟨-m,by ring⟩⟩
  · intro m _ n _ he
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne' : (q:ℤ) ≠ 0) (add_left_cancel he)
  · intro n hn
    obtain ⟨hx,hp,he⟩ := mem_filter.mp hn
    obtain ⟨m,hm⟩ := Int.modEq_iff_dvd.mp he.symm
    have he' : b + q*m = n := by linarith
    exact ⟨m,mem_filter.mpr ⟨(mem_scaledI hq).mpr (he' ▸ hx),he' ▸ hp⟩,he'⟩

theorem residue_count {M : ℕ} (hM : 0 < M) (t : ZMod M) {v u : ℝ} (hvu : v ≤ u) :
    |(((spanI v u).filter fun n : ℤ => (n:ZMod M) = t).card:ℝ) - (u-v)/M| ≤ 1 := by
  let : NeZero M := ⟨hM.ne'⟩
  have he : ((spanI v u).filter fun n : ℤ => (n:ZMod M) = t) =
      ((spanI v u).filter fun n => n ≡ (t.val:ℤ) [ZMOD (M:ℤ)]) := by
    ext n
    rw [mem_filter,mem_filter,← ZMod.intCast_eq_intCast_iff]
    simp
  have hc := card_congr_class (fun _ => True) hM (t.val:ℤ) v u
  simp only [true_and,filter_true] at hc
  rw [he,hc,scaledI]
  have ht := spanI_error (div_le_div_of_nonneg_right
    (sub_le_sub_right hvu (t.val:ℝ)) (by positivity : (0:ℝ) ≤ M))
  rw [← sub_div,sub_sub_sub_cancel_right] at ht
  simpa only [Int.cast_natCast] using ht

theorem classes_count {M : ℕ} (hM : 0 < M) (T : Finset (ZMod M)) {v u : ℝ} (hvu : v ≤ u) :
    |(((spanI v u).filter fun n : ℤ => (n:ZMod M) ∈ T).card:ℝ) - (u-v)*(T.card / (M:ℝ))| ≤ T.card := by
  rw [← sum_card_fiberwise_eq_card_filter (spanI v u) T (fun n : ℤ => (n:ZMod M)),Nat.cast_sum]
  have he : (u-v)*(T.card / (M:ℝ)) = ∑ _ ∈ T, (u-v)/(M:ℝ) := by
    rw [sum_const,nsmul_eq_mul]
    ring
  rw [he,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun t _ => residue_count hM t hvu)).trans
  simp

end GroupIntersective.Sieve
