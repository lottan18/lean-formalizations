import FunctionFieldSarkozy.InverseRoots

/-! The finite coefficient sums of the Hayes L-series. Removing one
irreducible from the allowable factors multiplies the series by its local
Euler factor. -/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {ℓ n : ℕ} {r f g p : K[X]}

def dir (ν : AddChar (Classes r ℓ) ℂ) (f : K[X]) :=
  if h : f.Monic ∧ IsUnit (AdjoinRoot.mk r f) then
    ν (Additive.ofMul h.2.unit,leading ℓ h.1) else 0

omit [Fintype K] in
theorem dir_mul (ν : AddChar (Classes r ℓ) ℂ) (hf : f.Monic) (hg : g.Monic) :
    dir ν (f*g) = dir ν f * dir ν g := by
  by_cases h : IsUnit (AdjoinRoot.mk r f) ∧ IsUnit (AdjoinRoot.mk r g)
  · have hh : IsUnit (AdjoinRoot.mk r (f*g)) := by rw [map_mul]; exact h.1.mul h.2
    rw [dir,dif_pos ⟨hf.mul hg,hh⟩,dir,dif_pos ⟨hf,h.1⟩,dir,dif_pos ⟨hg,h.2⟩,
      ← AddChar.map_add_eq_mul]
    apply congrArg ν
    apply Prod.ext
    · apply Additive.toMul.injective
      apply Units.ext
      exact map_mul (AdjoinRoot.mk r) f g
    · exact leading_mul ℓ hf hg
  have hn : ¬ IsUnit (AdjoinRoot.mk r (f*g)) := by rwa [map_mul,IsUnit.mul_iff]
  rw [dir,dif_neg (fun ht => hn ht.2)]
  by_cases h1 : IsUnit (AdjoinRoot.mk r f)
  · have h2 : ¬ IsUnit (AdjoinRoot.mk r g) := fun e => h ⟨h1,e⟩
    simp [dir,h2]
  · simp [dir,h1]

omit [Fintype K] in
theorem dir_one (ν : AddChar (Classes r ℓ) ℂ) : dir ν 1 = 1 := by
  have h : IsUnit (AdjoinRoot.mk r 1) := by rw [map_one]; exact isUnit_one
  have hn : dir ν 1 ≠ 0 := by
    rw [dir,dif_pos ⟨monic_one,h⟩]
    have he (a : Classes r ℓ) : ν a ≠ 0 := by
      intro hn
      have hh := ν.map_add_eq_mul a (-a)
      simp [hn] at hh
    exact he _
  apply mul_left_cancel₀ hn
  rw [← dir_mul ν monic_one monic_one,one_mul,mul_one]

def sift (K : Type*) [Field K] [Fintype K] (n : ℕ) (S : Finset K[X]) :=
  (level K n n).filter (fun f => ∀ p ∈ S, ¬p ∣ f)

theorem mem_sift {S : Finset K[X]} :
    f ∈ sift K n S ↔ f.Monic ∧ f.natDegree = n ∧ ∀ p ∈ S, ¬p ∣ f := by
  simp only [sift,level,monics,mem_filter,mem_box]
  exact ⟨fun h => ⟨h.1.1.2,h.1.2,h.2⟩,fun h => ⟨⟨⟨h.2.1.le,h.1⟩,h.2.1⟩,h.2.2⟩⟩

def weight (ν : AddChar (Classes r ℓ) ℂ) (n : ℕ) (S : Finset K[X]) :=
  ∑ f ∈ sift K n S, dir ν f

theorem sift_multiples {S : Finset K[X]} (hp : Irreducible p) (hm : p.Monic)
    (hs : ∀ g ∈ S, Irreducible g ∧ g.Monic) (hn : p ∉ S) (hd : p.natDegree ≤ n)
    (ν : AddChar (Classes r ℓ) ℂ) :
    ∑ f ∈ sift K n S with p ∣ f, dir ν f = dir ν p * weight ν (n-p.natDegree) S := by
  rw [weight,mul_sum]
  symm
  refine sum_bij (fun g _ => p*g) ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨hg,he,ha⟩ := mem_sift.mp hg
    refine mem_filter.mpr ⟨mem_sift.mpr ⟨hm.mul hg,by
      rw [natDegree_mul hp.ne_zero hg.ne_zero,he,Nat.add_sub_of_le hd],?_⟩,dvd_mul_right _ _⟩
    intro q hq h
    obtain ⟨hi,hq'⟩ := hs q hq
    rcases hi.prime.dvd_or_dvd h with h|h
    · apply hn
      rwa [← (hi.associated_of_dvd hp h).eq_of_normalized hq'.normalize_eq_self hm.normalize_eq_self]
    exact ha q hq h
  · exact fun _ _ _ _ h => mul_left_cancel₀ hp.ne_zero h
  · intro f hf
    obtain ⟨hf,g,rfl⟩ := mem_filter.mp hf
    obtain ⟨hm',he,ha⟩ := mem_sift.mp hf
    have hg : g.Monic := by
      rw [Monic,leadingCoeff_mul,hm.leadingCoeff,one_mul] at hm'
      exact hm'
    rw [natDegree_mul hp.ne_zero hg.ne_zero] at he
    exact ⟨g,mem_sift.mpr ⟨hg,by omega,fun q hq h => ha q hq (dvd_mul_of_dvd_right h p)⟩,rfl⟩
  · exact fun g hg => (dir_mul ν hm (mem_sift.mp hg).1).symm

theorem weight_insert {S : Finset K[X]} (hp : Irreducible p) (hm : p.Monic)
    (hs : ∀ g ∈ S, Irreducible g ∧ g.Monic) (hn : p ∉ S)
    (ν : AddChar (Classes r ℓ) ℂ) (n : ℕ) :
    weight ν n (insert p S) = weight ν n S -
      (if p.natDegree ≤ n then dir ν p * weight ν (n-p.natDegree) S else 0) := by
  have he : sift K n (insert p S) = (sift K n S).filter (fun f => ¬p ∣ f) := by
    ext f
    rw [mem_filter,mem_sift,mem_sift,forall_mem_insert]
    tauto
  have ht := sum_filter_add_sum_filter_not (sift K n S) (fun f => p ∣ f) (dir ν)
  change _ + _ = weight ν n S at ht
  rw [← ht,weight,he]
  split
  next hd => rw [sift_multiples hp hm hs hn hd,add_sub_cancel_left]
  next hd =>
    rw [sum_eq_zero (s:=(sift K n S).filter (fun f => p ∣ f)),zero_add,sub_zero]
    intro f hf
    obtain ⟨hf,h⟩ := mem_filter.mp hf
    obtain ⟨hm',he,_⟩ := mem_sift.mp hf
    exact (hd ((natDegree_le_of_dvd h hm'.ne_zero).trans_eq he)).elim

end
end FunctionFieldSarkozy.Paper.Hayes
