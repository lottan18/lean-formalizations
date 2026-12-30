import GroupIntersective.Fourier

/-! Independent coordinates for the arithmetic level inequality. Coordinates
outside a given finite set are zero-padded to keep one common ambient type. -/
noncomputable section
open Finset Function
open scoped Classical
namespace GroupIntersective.GS

abbrev Point := ℕ → ℕ

def grid (S : Finset ℕ) : Finset Point :=
  (Fintype.piFinset (fun q : S => range q.val)).image
    fun f => fun q => if h : q ∈ S then f ⟨q,h⟩ else 0

variable {S T : Finset ℕ} {q : ℕ} {x : Point}

theorem mem_grid : x ∈ grid S ↔
    (∀ q ∈ S, x q < q) ∧ (∀ q ∉ S, x q = 0) := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    refine ⟨fun q hq => ?_,fun q hq => by simp [hq]⟩
    simp only [dif_pos hq]
    exact mem_range.mp ((Fintype.mem_piFinset.mp hf) ⟨q,hq⟩)
  · rintro ⟨hin,hout⟩
    refine mem_image.mpr ⟨fun q => x q.val, Fintype.mem_piFinset.mpr
      (fun q => mem_range.mpr (hin _ q.property)), ?_⟩
    funext q
    by_cases hq : q ∈ S
    · simp [hq]
    · simp [hq,hout q hq]

@[simp] theorem grid_empty : grid ∅ = {0} := by
  ext x
  simp [mem_grid,funext_iff]

@[simp] theorem card_grid (S : Finset ℕ) : (grid S).card = modulus S := by
  unfold grid
  rw [card_image_of_injective, Fintype.card_piFinset]
  · simp only [card_range]
    exact (prod_subtype S (p := fun q => q ∈ S) (fun _ => Iff.rfl) id).symm
  · intro a b h
    funext q
    simpa [q.property] using congrFun h q.val

def patch (T : Finset ℕ) (x y : Point) : Point := fun i => if i ∈ T then y i else x i

@[simp] theorem patch_empty (x y : Point) : patch ∅ x y = x := by ext; simp [patch]

theorem grid_union {R : Type} [AddCommMonoid R] (h : Disjoint S T)
    (f : Point → R) :
    ∑ z ∈ grid (S ∪ T), f z = ∑ x ∈ grid S, ∑ y ∈ grid T, f (patch T x y) := by
  let trim (U : Finset ℕ) (z : Point) := patch U 0 z
  have ht (U : Finset ℕ) (hu : U ⊆ S ∪ T) (z : Point) (hz : z ∈ grid (S ∪ T)) :
      trim U z ∈ grid U := mem_grid.mpr
    ⟨fun i hi => by simpa [trim,patch,hi] using (mem_grid.mp hz).1 i (hu hi),
      fun i hi => by simp [trim,patch,hi]⟩
  rw [←sum_product']
  symm
  refine sum_bij' (fun p _ => patch T p.1 p.2) (fun z _ => (trim S z,trim T z))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    dsimp only at hx hy
    refine mem_grid.mpr ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_cases ht : i ∈ T
      · simpa [patch,ht] using (mem_grid.mp hy).1 i ht
      · simpa [patch,ht] using (mem_grid.mp hx).1 i ((mem_union.mp hi).resolve_right ht)
    · simp only [mem_union,not_or] at hi
      simp [patch,hi.2,(mem_grid.mp hx).2 i hi.1]
  · exact fun z hz => mem_product.mpr ⟨ht _ subset_union_left z hz,ht _ subset_union_right z hz⟩
  · rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    dsimp only at hx hy
    refine Prod.ext ?_ ?_
    · funext i
      by_cases hi : i ∈ S
      · simp [trim,patch,hi,disjoint_left.mp h hi]
      · simp [trim,patch,hi,(mem_grid.mp hx).2 i hi]
    · funext i
      by_cases hi : i ∈ T
      · simp [trim,patch,hi]
      · simp [trim,patch,hi,(mem_grid.mp hy).2 i hi]
  · intro z hz
    funext i
    by_cases hi : i ∈ S ∪ T
    · rcases mem_union.mp hi with hs|ht
      · simp [trim,patch,hs,disjoint_left.mp h hs]
      · simp [trim,patch,ht]
    · have hu := (mem_grid.mp hz).2 i hi
      simp [trim,patch,hu]

theorem grid_insert {R : Type} [AddCommMonoid R] (hq : q ∉ S)
    (f : Point → R) :
    ∑ z ∈ grid (insert q S), f z = ∑ x ∈ grid S, ∑ r ∈ range q, f (update x q r) := by
  rw [show insert q S = S ∪ {q} by ext; simp,grid_union (by simpa using hq)]
  refine sum_congr rfl fun x _ => ?_
  symm
  refine sum_bij' (fun r _ => update (0 : Point) q r) (fun z _ => z q)
    ?_ ?_ (fun _ _ => update_self _ _ _) ?_ ?_
  · intro r hr
    refine mem_grid.mpr ⟨fun i hi => ?_,fun i hi => ?_⟩
    · rw [mem_singleton.mp hi,update_self]; exact mem_range.mp hr
    · rw [update_of_ne (by simpa using hi)]; rfl
  · exact fun z hz => mem_range.mpr ((mem_grid.mp hz).1 q (mem_singleton_self _))
  · intro z hz
    funext i
    by_cases he : i=q
    · simp [he]
    · rw [update_of_ne he,(mem_grid.mp hz).2 i (by simpa using he)]; rfl
  · intro r hr
    congr 1
    funext i
    by_cases hi : i=q <;> simp [patch,hi]

def avg (S : Finset ℕ) (f : Point → ℝ) := (∑ z ∈ grid S, f z)/(modulus S:ℝ)

@[simp] theorem avg_empty (f : Point → ℝ) : avg ∅ f = f 0 := by simp [avg,modulus]

theorem avg_union (h : Disjoint S T) (f : Point → ℝ) :
    avg (S ∪ T) f = avg S (fun x => avg T fun y => f (patch T x y)) := by
  unfold avg
  rw [grid_union h,←sum_div,modulus,prod_union h,Nat.cast_mul,mul_comm,div_mul_eq_div_div]
  rfl

theorem avg_insert (hq : q ∉ S) (f : Point → ℝ) :
    avg (insert q S) f = avg S (fun x => (∑ r ∈ range q, f (update x q r)) / q) := by
  unfold avg
  rw [grid_insert hq,←sum_div,modulus,prod_insert hq,Nat.cast_mul,div_mul_eq_div_div]
  rfl

theorem avg_mono {f g : Point → ℝ} (h : ∀ x ∈ grid S, f x ≤ g x) : avg S f ≤ avg S g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)
theorem avg_congr {f g : Point → ℝ} (h : ∀ x ∈ grid S, f x = g x) : avg S f = avg S g :=
  congrArg (· / (modulus S:ℝ)) (sum_congr rfl h)
theorem avg_add (S : Finset ℕ) (f g : Point → ℝ) :
    avg S (fun x => f x + g x) = avg S f + avg S g := by rw [avg,sum_add_distrib,add_div]; rfl
theorem avg_mul (S : Finset ℕ) (r : ℝ) (f : Point → ℝ) :
    avg S (fun x => r * f x) = r * avg S f := by rw [avg,←mul_sum,mul_div_assoc]; rfl
theorem avg_sum {ι : Type} (S : Finset ℕ) (I : Finset ι) (f : ι → Point → ℝ) :
    avg S (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, avg S (f i) := by
  simp only [avg]
  rw [sum_comm,sum_div]


theorem mod_pos (h : ∀ q ∈ S, 0 < q) : 0 < modulus S := prod_pos h

theorem avg_const (h : ∀ q ∈ S, 0 < q) (r : ℝ) :
    avg S (fun _ => r) = r := by
  have := mod_pos h
  rw [avg,sum_const,card_grid,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem avg_nonneg {f : Point → ℝ} (h : ∀ x ∈ grid S, 0 ≤ f x) : 0 ≤ avg S f :=
  div_nonneg (sum_nonneg h) (by positivity)

theorem avg_trim (h : S ⊆ T) (hp : ∀ q ∈ T, 0 < q) {f : Point → ℝ}
    (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) :
    avg T f = avg S f := by
  conv_lhs => rw [←union_sdiff_of_subset h, avg_union disjoint_sdiff]
  refine avg_congr fun x _ => ?_
  rw [← avg_const (S := T \ S) (fun q hq => hp q (mem_sdiff.mp hq).1) (f x)]
  exact avg_congr fun y _ => hf _ _ fun i hi => by simp [patch,hi]

end GroupIntersective.GS
