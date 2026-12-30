import Early.CoverOrbit

/-! Implementing the stabilizer for the next congruence.
An integral translation n is stored modulo the lcm P of the already
chosen moduli. To act on an additional modulus m, we lift the possible
translations from P to lcm(P,m). Multipliers are kept modulo the
ambient period M throughout. -/
open Finset
namespace Early.Cover.Table

abbrev UnitMod (M : ℕ) (a : ℤ) := ∃ b : ℤ, b*a ≡ 1 [ZMOD (M:ℤ)]

def Fixes (S : System) (a n : ℤ) := ∀ c ∈ S, act a n c = c

structure Stabilizes (M P : ℕ) (S : System) (H : List Map) : Prop where
  fixes : ∀ g ∈ H, UnitMod M g.1 ∧ Fixes S g.1 g.2
  full : ∀ a n : ℤ, UnitMod M a → Fixes S a n →
    ∃ g ∈ H, (g.1:ℤ) ≡ a [ZMOD (M:ℤ)] ∧ (g.2:ℤ) ≡ n [ZMOD (P:ℤ)]

variable {M P m r : ℕ} {a n : ℤ} {g : Map} {s : Node} {S : System}

theorem reduce (a : ℤ) (hm : 0 < M) :
    ∃ t < M, (t:ℤ) ≡ a [ZMOD (M:ℤ)] := by
  have hp := Int.emod_lt_of_pos a (by omega : 0 < (M:ℤ))
  have hn := Int.emod_nonneg a (by omega : (M:ℤ) ≠ 0)
  exact ⟨(a%M).toNat,by omega,by simp [Int.ModEq,Int.toNat_of_nonneg hn]⟩

theorem start_stabilizes (hm : 0 < M) : Stabilizes M 1 ∅ (start M).H := by
  constructor
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    have he := beq_iff_eq.mp (List.mem_filter.mp ha).2
    exact ⟨(inverse_iff _ _).mpr (by simpa [Nat.Coprime] using he),by simp [Fixes]⟩
  · intro a n ha _
    obtain ⟨t,ht,he⟩ := reduce a hm
    obtain ⟨b,hb⟩ := ha
    have hu := (inverse_iff (t:ℤ) M).mp ⟨b,(he.mul_left b).trans hb⟩
    refine ⟨(t,0),List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨List.mem_range.mpr ht,?_⟩,rfl⟩,
      he,?_⟩
    · simpa [Nat.Coprime] using hu
    · simp [Int.ModEq]

theorem act_nat (g : Map) (m r : ℕ) : act g.1 g.2 (r,m) = (value g m r,m) := by
  simp only [act,value,←Int.natCast_mul,←Int.natCast_add,←Int.natCast_emod,Int.toNat_natCast]

theorem act_match (hp : 0 < m) (hu : m ∣ M) (hv : m ∣ P)
    (ha : (g.1:ℤ) ≡ a [ZMOD (M:ℤ)]) (hn : (g.2:ℤ) ≡ n [ZMOD (P:ℤ)]) :
    act g.1 g.2 (r,m) = act a n (r,m) := by
  refine Prod.ext ?_ rfl
  apply Int.ofNat_injective
  change ((act g.1 g.2 (r,m)).1:ℤ) = ((act a n (r,m)).1:ℤ)
  rw [act_residue _ _ (show 0 < (r,m).2 from hp),act_residue _ _ (show 0 < (r,m).2 from hp)]
  exact ((ha.of_dvd (Nat.cast_dvd_cast hu)).mul_right (r:ℤ)).add
    (hn.of_dvd (Nat.cast_dvd_cast hv))

theorem lift_translation (hp : 0 < P) (hm : 0 < m) (v : ℕ)
    (hn : (v:ℤ) ≡ n [ZMOD (P:ℤ)]) :
    ∃ t < P.lcm m/P, ((v+t*P:ℕ):ℤ) ≡ n [ZMOD (P.lcm m:ℤ)] := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hn
  have hd := Nat.dvd_lcm_left P m
  have hq : 0 < P.lcm m/P := Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos hp hm) hd) hp
  obtain ⟨t,ht,he⟩ := reduce z hq
  obtain ⟨d,hd'⟩ := Int.modEq_iff_dvd.mp he
  refine ⟨t,ht,Int.modEq_iff_dvd.mpr ⟨d,?_⟩⟩
  have hl : (P:ℤ)*((P.lcm m/P:ℕ):ℤ) = (P.lcm m:ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hd
  push_cast
  rw [←hl,mul_assoc,←hd']
  nlinarith

theorem Stabilizes.lift (hs : Stabilizes M s.P S s.H) (hp : 0 < s.P) (hm : 0 < m)
    (hv : Valid S) (he : s.P = period S) (hd : s.P ∣ M) :
    Stabilizes M (s.P.lcm m) S (lifts s m) := by
  constructor
  · intro g hg
    obtain ⟨u,hu,hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨ha,hn⟩ := hs.fixes u hu
    refine ⟨ha,?_⟩
    rintro ⟨r,j⟩ hc
    have hj : j ∣ s.P := he.symm ▸ divides_period hc
    have hl : ((u.2+t*s.P:ℕ):ℤ) ≡ (u.2:ℤ) [ZMOD (s.P:ℤ)] := by
      simp [Int.ModEq,Int.add_emod]
    exact (act_match (g := (u.1,u.2+t*s.P)) (by have := hv _ hc; simp at this; omega)
      (hj.trans hd) hj (Int.ModEq.refl _) hl).trans (hn _ hc)
  · intro a n ha hn
    obtain ⟨u,hu,h₁,h₂⟩ := hs.full a n ha hn
    obtain ⟨t,ht,he⟩ := lift_translation hp hm _ h₂
    exact ⟨(u.1,u.2+t*s.P),List.mem_flatMap.mpr
      ⟨u,hu,List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩⟩,h₁,he⟩


theorem Stabilizes.step (hs : Stabilizes M (s.P.lcm m) S (lifts s m))
    (hp : 0 < m) (hd : m ∣ M) (r : ℕ) :
    Stabilizes M (s.P.lcm m) (insert (r,m) S) (Table.step M s m r).H := by
  constructor
  · intro g hg
    obtain ⟨hg,he⟩ := List.mem_filter.mp hg
    obtain ⟨hu,hf⟩ := hs.fixes g hg
    refine ⟨hu,fun c hc => ?_⟩
    rcases mem_insert.mp hc with rfl|hc
    · rw [act_nat,beq_iff_eq.mp he]
    · exact hf c hc
  · intro a n ha hn
    obtain ⟨g,hg,hu,hv⟩ := hs.full a n ha (fun c hc => hn c (mem_insert_of_mem hc))
    refine ⟨g,List.mem_filter.mpr ⟨hg,?_⟩,hu,hv⟩
    have he := (act_match hp hd (Nat.dvd_lcm_right _ _) hu hv).trans
      (hn (r,m) (mem_insert_self _ _))
    rw [act_nat] at he
    exact beq_iff_eq.mpr (congrArg Prod.fst he)

theorem Stabilizes.allowed_min (hs : Stabilizes M (s.P.lcm m) S (lifts s m))
    (hp : 0 < m) (hd : m ∣ M) (hr : allowed s m r)
    (ha : UnitMod M a) (hn : Fixes S a n) : r ≤ (act a n (r,m)).1 := by
  obtain ⟨g,hg,hu,hv⟩ := hs.full a n ha hn
  rw [←act_match hp hd (Nat.dvd_lcm_right _ _) hu hv,act_nat]
  exact of_decide_eq_true (List.all_eq_true.mp hr g hg)

end Early.Cover.Table
