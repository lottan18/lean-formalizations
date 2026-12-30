import Early.CoverStage
import Early.CoverAffine

/-! The normalization in Proposition 3.2. Translation fixes 0 mod 9
and 0 mod 16 by CRT. Multiplication by 1 or −1 fixes 1 mod 3. -/
open Finset
namespace Early.Cover

def Large (S : System) := Valid S ∧ Distinct S ∧ high S 3 ∧ S.card ≤ 11 ∧ CoversInt S

variable {S T : System} {a b n : ℤ}

theorem Large.data (h : Large S) :
    S.card = 11 ∧ Irredundant S ∧ S.image Prod.snd = eleven.toFinset :=
  eleven_only h.1 h.2.1 (h.1.covers_iff.mpr h.2.2.2.2) h.2.2.1 h.2.2.2.1

theorem Large.period_dvd (h : Large S) : period S ∣ 144 := by
  apply Finset.lcm_dvd
  intro c hc
  have he : ∀ m ∈ eleven, m ∣ 144 := by decide +kernel
  exact he _ (List.mem_toFinset.mp (h.data.2.2 ▸ (mem_image_of_mem Prod.snd hc) :
    c.2 ∈ eleven.toFinset))

theorem Large.transform (h : Large S) (hu : b*a ≡ 1 [ZMOD (period S:ℤ)]) (n : ℤ) :
    Large (affine a n S) := by
  obtain ⟨hv,hd,hl,hk,hc⟩ := h
  refine ⟨hv.transform a n,hd.transform a n,?_,by rw [hd.card_affine]; exact hk,
    affine_cover hv hu n hc⟩
  intro c hs
  obtain ⟨d,hd',rfl⟩ := mem_image.mp hs
  exact hl d hd'

theorem Large.contains (h : Large S) {m : ℕ} (hm : m ∈ eleven) :
    ∃ r, (r,m) ∈ S := by
  have hu := List.mem_toFinset.mpr hm
  rw [←h.data.2.2] at hu
  obtain ⟨⟨r,k⟩,hr,rfl⟩ := mem_image.mp hu
  exact ⟨r,hr⟩

private theorem sign_choice (r w : ℤ) (h : ¬ r ≡ w [ZMOD 3]) :
    ∃ a : ℤ, a*a = 1 ∧ a*r+(-(a*w)) ≡ 1 [ZMOD 3] := by
  unfold Int.ModEq at *
  by_cases he : (r-w)%3=1
  · refine ⟨1,by norm_num,?_⟩
    simp only [one_mul]
    omega
  · refine ⟨-1,by norm_num,?_⟩
    simp only [neg_one_mul,neg_neg]
    omega

theorem Large.normalize (h : Large S) :
    ∃ T, Large T ∧ Equivalent S T ∧ ∀ c ∈ given, c ∈ T := by
  obtain ⟨r₃,h₃⟩ := h.contains (m := 3) (by decide)
  obtain ⟨r₉,h₉⟩ := h.contains (m := 9) (by decide)
  obtain ⟨r₁₆,h₁₆⟩ := h.contains (m := 16) (by decide)
  obtain ⟨w,hw₉,hw₁₆⟩ := Nat.chineseRemainder (by decide : Nat.Coprime 9 16) r₉ r₁₆
  have he : ¬ (r₃:ℤ) ≡ w [ZMOD 3] := by
    intro he
    have hu : r₃ ≡ w [MOD 3] := by exact_mod_cast he
    have hv := hu.trans (hw₉.of_dvd (by decide : 3 ∣ 9))
    have ht : r₉%3 = r₃ := Eq.trans hv.symm (Nat.mod_eq_of_lt (h.1 _ h₃).2)
    have hh := no_containment (h.1.covers_iff.mpr h.2.2.2.2) h.data.2.1 h₃ h₉ (by simp)
    simp [containsClass,ht] at hh
  obtain ⟨a,ha,hact⟩ := sign_choice r₃ w he
  have hi : a*a ≡ 1 [ZMOD (period S:ℤ)] := by rw [ha]
  let n := -(a*(w:ℤ))
  have hz (m r : ℕ) (hm : 0 < m) (hr : (r,m) ∈ S) (hw : w ≡ r [MOD m]) :
      (0,m) ∈ affine a n S := by
    refine mem_image.mpr ⟨(r,m),hr,(act_iff hm hm).mpr ⟨rfl,?_⟩⟩
    have hu := ((Int.natCast_modEq_iff.mpr hw.symm).mul_left a).add_right n
    simpa [n] using hu
  have ht : (1,3) ∈ affine a n S :=
    mem_image.mpr ⟨(r₃,3),h₃,(act_iff (by norm_num) (by norm_num)).mpr ⟨rfl,by simpa using hact⟩⟩
  refine ⟨_,h.transform hi n,⟨a,a,n,hi,rfl⟩,?_⟩
  simpa [given] using And.intro ht (And.intro (hz 9 r₉ (by decide) h₉ hw₉)
    (hz 16 r₁₆ (by decide) h₁₆ hw₁₆))

theorem Large.eight_cases (h : Large S) (hg : ∀ c ∈ given, c ∈ S) :
    ∃ R ∈ eight, S = R.toFinset := by
  have hv : divides S 144 := fun _ hc => (divides_period hc).trans h.period_dvd
  refine Stage.complete (L := given) (I := openRows 144 given) (ms := pending) ?_
    h.1 (h.1.covers_iff.mpr h.2.2.2.2) h.2.1 hv h.data.2.1 enumerate_eight
  refine ⟨hg,?_,?_,by decide,by decide,(List.nodup_range.filter _),?_⟩
  · intro c hc hn
    have he : c.2 ∈ eleven := List.mem_toFinset.mp
      (h.data.2.2 ▸ (mem_image_of_mem Prod.snd hc) : c.2 ∈ eleven.toFinset)
    have hu : ∀ m ∈ eleven, m ∈ pending ∨ ∃ d ∈ given, d.2=m := by decide
    rcases hu c.2 he with ht|⟨d,hd,he⟩
    · exact ht
    · exact (hn ((h.2.1 (hg d hd) hc he) ▸ hd)).elim
  · intro m hm
    have hu : ∀ m ∈ pending, m ∈ eleven := by decide
    obtain ⟨r,hr⟩ := h.contains (hu m hm)
    exact ⟨(r,m),hr,rfl⟩
  · intro x hx
    obtain ⟨hx,hu⟩ := List.mem_filter.mp hx
    exact ⟨List.mem_range.mp hx,fun c hc => by simpa [Meets] using List.all_eq_true.mp hu c hc⟩

end Early.Cover
