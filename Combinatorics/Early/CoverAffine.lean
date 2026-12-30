import Early.CoverBasic
import Mathlib.RingTheory.Int.Basic

/-! Proposition 2.7 and the affine equivalence relation. The inverse
multiplier is recorded modulo the common period. -/
open Finset
namespace Early.Cover

def act (a n : ℤ) (c : Class) : Class :=
  (((a*c.1+n) % (c.2:ℤ)).toNat,c.2)

def affine (a n : ℤ) (S : System) := S.image (act a n)

def Equivalent (S T : System) : Prop :=
  ∃ a b n : ℤ, b*a ≡ 1 [ZMOD (period S:ℤ)] ∧ affine a n S = T

variable {S T U : System} {a b n : ℤ} {c : Class}

theorem inverse_iff (a : ℤ) (M : ℕ) :
    (∃ b : ℤ, b*a ≡ 1 [ZMOD (M:ℤ)]) ↔ a.natAbs.Coprime M := by
  rw [show a.natAbs.Coprime M ↔ IsCoprime a (M:ℤ) by simp [Int.isCoprime_iff_nat_coprime]]
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨d,hd⟩ := Int.modEq_iff_dvd.mp h
    exact ⟨b,d,by nlinarith⟩
  · rintro ⟨b,d,h⟩
    exact ⟨b,Int.modEq_iff_dvd.mpr ⟨d,by nlinarith⟩⟩

@[simp] theorem act_modulus (a n : ℤ) (c : Class) : (act a n c).2 = c.2 := rfl

theorem act_residue (a n : ℤ) (h : 0 < c.2) :
    ((act a n c).1:ℤ) = (a*c.1+n) % (c.2:ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem act_modEq (a n : ℤ) (h : 0 < c.2) :
    ((act a n c).1:ℤ) ≡ a*c.1+n [ZMOD (c.2:ℤ)] := by
  rw [act_residue a n h]
  simp [Int.ModEq]

theorem act_iff {r m : ℕ} (hm : 0 < c.2) (hr : r < m) :
    act a n c = (r,m) ↔ c.2 = m ∧ a*c.1+n ≡ r [ZMOD (m:ℤ)] := by
  constructor
  · intro h
    have h' : c.2=m := congrArg Prod.snd h
    have ht := (act_modEq a n hm).symm
    rw [h,h'] at ht
    exact ⟨h',ht⟩
  · rintro ⟨he,ht⟩
    subst m
    have hu : (a*c.1+n)%(c.2:ℤ)=r := Eq.trans ht
      (Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr))
    exact Prod.ext (by simp [act,hu]) rfl

@[simp] theorem period_affine (a n : ℤ) (S : System) : period (affine a n S) = period S := by
  rw [period,affine,lcm_image]; rfl

theorem Valid.transform (h : Valid S) (a n : ℤ) : Valid (affine a n S) := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
  obtain ⟨hm,_⟩ := h d hd
  refine ⟨hm,?_⟩
  have ht := Int.emod_lt_of_pos (a*d.1+n) (by omega : 0 < (d.2:ℤ))
  simp only [act]; omega

theorem Distinct.transform (h : Distinct S) (a n : ℤ) : Distinct (affine a n S) := by
  intro c hc d hd he
  obtain ⟨c,hc',rfl⟩ := mem_image.mp hc
  obtain ⟨d,hd',rfl⟩ := mem_image.mp hd
  exact congrArg _ (h hc' hd' he)

theorem Distinct.card_affine (h : Distinct S) (a n : ℤ) : (affine a n S).card = S.card :=
  card_image_of_injOn fun x hx y hy he => h hx hy (show (act a n x).2=(act a n y).2 from congrArg Prod.snd he)

theorem affine_comp (hv : Valid S) (a b n k : ℤ) :
    affine b k (affine a n S) = affine (b*a) (b*n+k) S := by
  rw [affine,affine,image_image,affine]
  refine image_congr fun c hc => ?_
  have hp : 0 < c.2 := by have := hv c hc; omega
  have he := ((act_modEq a n hp).mul_left b).add_right k
  change act b k (act a n c) = _
  refine Prod.ext ?_ rfl
  apply Int.ofNat_injective
  change ((act b k (act a n c)).1:ℤ) = ((act (b*a) (b*n+k) c).1:ℤ)
  rw [act_residue _ _ (show 0 < (act a n c).2 from hp),act_residue (b*a) (b*n+k) hp,act_modulus]
  convert (show (b*↑(act a n c).1+k)%(c.2:ℤ) = (b*(a*c.1+n)+k)%(c.2:ℤ) from he) using 1
  ring_nf

theorem acts_trivially (hv : Valid S) (ha : a ≡ 1 [ZMOD (period S:ℤ)]) :
    affine a 0 S = S := by
  have he (c) (hc : c ∈ S) : act a 0 c = c := by
    have ht := (ha.of_dvd (Nat.cast_dvd_cast (divides_period hc))).mul_right (c.1:ℤ)
    exact (act_iff (by have := hv c hc; omega) (hv c hc).2).mpr ⟨rfl,by simpa using ht⟩
  exact (image_congr (g := id) he).trans image_id

theorem affine_inverse (hv : Valid S) (h : b*a ≡ 1 [ZMOD (period S:ℤ)]) (n : ℤ) :
    affine b (-(b*n)) (affine a n S) = S := by
  rw [affine_comp hv,add_neg_cancel,acts_trivially hv h]

theorem Equivalent.refl (hv : Valid S) : Equivalent S S :=
  ⟨1,1,0,by simp,acts_trivially hv (Int.ModEq.refl _)⟩

theorem Equivalent.symm (hv : Valid S) (h : Equivalent S T) : Equivalent T S := by
  obtain ⟨a,b,n,ha,rfl⟩ := h
  exact ⟨b,a,-(b*n),by rw [period_affine,mul_comm]; exact ha,affine_inverse hv ha n⟩

theorem Equivalent.trans (hv : Valid S) (h : Equivalent S T) (h' : Equivalent T U) :
    Equivalent S U := by
  obtain ⟨a,b,n,ha,rfl⟩ := h
  obtain ⟨c,d,k,hc,rfl⟩ := h'
  rw [period_affine] at hc
  refine ⟨c*a,d*b,c*n+k,?_,(affine_comp hv a c n k).symm⟩
  rw [show d*b*(c*a) = d*c*(b*a) by ring]
  simpa using hc.mul ha

theorem affine_cover (hv : Valid S) (h : b*a ≡ 1 [ZMOD (period S:ℤ)])
    (n : ℤ) (hc : CoversInt S) : CoversInt (affine a n S) := by
  intro y
  obtain ⟨c,hcs,he⟩ := hc (b*(y-n))
  refine ⟨act a n c,mem_image_of_mem _ hcs,?_⟩
  have hm : a*b ≡ 1 [ZMOD (c.2:ℤ)] :=
    (mul_comm b a) ▸ h.of_dvd (Nat.cast_dvd_cast (divides_period hcs))
  have hy := (hm.mul_right (y-n)).add_right n
  rw [mul_assoc,one_mul,sub_add_cancel] at hy
  exact (hy.symm.trans ((he.mul_left a).add_right n)).trans
    (act_modEq a n (by have := hv c hcs; omega)).symm

theorem proposition_2_7 (hv : Valid S) (h : a.natAbs.Coprime (period S)) (n : ℤ) :
    CoversInt S ↔ CoversInt (affine a n S) := by
  obtain ⟨b,hb⟩ := (inverse_iff _ _).mpr h
  refine ⟨affine_cover hv hb n,fun hc => ?_⟩
  have hu : a*b ≡ 1 [ZMOD (period (affine a n S):ℤ)] := by rw [period_affine,mul_comm]; exact hb
  simpa only [affine_inverse hv hb n] using affine_cover (hv.transform a n) hu (-(b*n)) hc

end Early.Cover
