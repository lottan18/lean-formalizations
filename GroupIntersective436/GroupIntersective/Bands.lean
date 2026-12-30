import GroupIntersective.Sample

/-! The indices β in §12 are represented by the integers β log L.
We can sum over the small-prime coordinate β₁ first since both estimates
hold for that entire union. Its weight is at most one. -/
noncomputable section
open Real Finset
namespace GroupIntersective.Sparse

variable {D B : ℝ} {t q d : ℕ} {z : ℕ × ℕ}

def largeAt (B : ℝ) (d q : ℕ) (i : Fin d) :=
  if h : (large q B).card = d then ((large q B).orderIsoOfFin h i).val else 1

def bands (B : ℝ) (d q : ℕ) (i : Fin d) := ⌊log (largeAt B d q i)⌋₊
def height {d : ℕ} (v : Fin d → ℕ) : ℝ := ∑ i, (v i:ℝ)

theorem large_card (h : InClass D B t d z) : (large z.1 B).card = d := by
  simpa only [kappa,Nat.add_sub_cancel] using h.2.2

theorem largeAt_mem (h : (large q B).card = d) (i : Fin d) :
    largeAt B d q i ∈ large q B := by
  rw [largeAt,dif_pos h]
  exact Subtype.property _

theorem prod_largeAt (h : (large q B).card = d) (g : ℕ → ℕ) :
    ∏ i : Fin d, g (largeAt B d q i) = ∏ p ∈ large q B, g p := by
  simp_rw [largeAt,dif_pos h]
  exact (Equiv.prod_comp ((large q B).orderIsoOfFin h).toEquiv
    (fun p => g p.val)).trans (prod_attach (large q B) g)

theorem large_product_le (hq : 0 < q) (B : ℝ) :
    star q * ∏ p ∈ large q B, p ≤ q := by
  have hp : initial q B > 0 := component_pos (fun _ hm =>
    (mem_filter.mp (mem_filter.mp hm).1).1)
  calc
    _ ≤ star q * component q (large q B) :=
      Nat.mul_le_mul_left _ (prod_le_prod fun p h => Nat.le_self_pow
        (by have := (light_data (mem_filter.mp h).1).2.2.1; omega) p)
    _ ≤ star q * (initial q B * component q (large q B)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hp)
    _ = q := by rw [split_rest,split hq]

theorem band_data (hB : exp 1 ≤ B) (h : (large q B).card = d) (i : Fin d) :
    1 ≤ bands B d q i ∧ B ≤ exp (bands B d q i+1) ∧
    largeAt B d q i ∈ band (bands B d q i) ∧ exp (bands B d q i) ≤ largeAt B d q i := by
  let p := largeAt B d q i
  obtain ⟨hpr,_,hb,_⟩ := large_prime (largeAt_mem h i)
  have hp : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
  have hl : 1 ≤ log p := (le_log_iff_exp_le hp).mpr (hB.trans hb.le)
  have hl' := Nat.floor_le (show 0 ≤ log p by linarith)
  have hu := (log_lt_iff_lt_exp hp).mp (Nat.lt_floor_add_one (log p))
  exact ⟨Nat.le_floor (by simpa using hl : ((1:ℕ):ℝ) ≤ log p),hb.le.trans hu.le,
    mem_filter.mpr ⟨mem_smallPrimes.mpr ⟨hpr,hu.le⟩,hl'⟩,
    (le_log_iff_exp_le hp).mp hl'⟩

theorem band_product (hB : exp 1 ≤ B) (h : (large q B).card = d) (hq : 0 < q) :
    (star q:ℝ)*exp (height (bands B d q)) ≤ q := by
  have hh := (Nat.cast_le (α:=ℝ)).mpr (large_product_le hq B)
  rw [← prod_largeAt h (fun p => p),Nat.cast_mul,Nat.cast_prod] at hh
  apply le_trans _ hh
  rw [height,exp_sum]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => (band_data hB h i).2.2.2)
    (by positivity)

theorem height_lower (hB : exp 1 ≤ B) (h : (large q B).card = d) :
    (d:ℝ) ≤ height (bands B d q) := by
  have hh : ∑ _ : Fin d, (1:ℝ) ≤ height (bands B d q) :=
    sum_le_sum fun i _ => by exact_mod_cast (band_data hB h i).1
  simpa using hh

theorem height_upper (hB : exp 1 ≤ B) (h : (large q B).card = d) (hq : 0 < q) :
    height (bands B d q) ≤ log q := by
  apply (le_log_iff_exp_le (by positivity)).mpr
  have hs : 1 ≤ (star q:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (star_full q).1)
  exact (le_mul_of_one_le_left (exp_pos _).le hs).trans (band_product hB h hq)

theorem degree_upper (hB : exp 1 ≤ B) (h : (large q B).card = d) (hq : 0 < q) :
    d * log B ≤ log q := by
  have hpos : 0 < B := (exp_pos _).trans_le hB
  have hp := (Nat.cast_le (α:=ℝ)).mpr (large_product_le hq B)
  rw [← prod_largeAt h (fun p => p),Nat.cast_mul,Nat.cast_prod] at hp
  have hs : 1 ≤ (star q:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (star_full q).1)
  have he : B^d ≤ (q:ℝ) := by
    have he : ∏ _ : Fin d, B ≤ ∏ i : Fin d, (largeAt B d q i:ℝ) :=
      prod_le_prod₀ (fun _ _ => hpos.le)
        (fun i _ => (large_prime (largeAt_mem h i)).2.2.1.le)
    simp only [prod_const,card_univ,Fintype.card_fin] at he
    exact he.trans ((le_mul_of_one_le_left (by positivity) hs).trans hp)
  rw [← log_pow]
  exact log_le_log (by positivity) he

end GroupIntersective.Sparse
