import Early.CoverBasic

/-! Prime-power coordinates for Proposition 3.1. The p-adic digit in
position j has p−1 available exclusions. Adding a multiple of L where
p^(j+1) ∤ L lets us avoid any p−1 prescribed residues modulo p^(j+1). -/
open Finset
namespace Early.Cover

abbrev Slot := ℕ × ℕ × ℕ

def value (u : Slot) := u.1^(u.2.1+1)
def legal (u : Slot) : Prop := u.1.Prime ∧ u.2.2 < u.1-1
def slots (n : ℕ) : Finset Slot :=
  n.primeFactors.biUnion fun p =>
    ((range (n.factorization p)) ×ˢ range (p-1)).image (Prod.mk p)

variable {n p j a b : ℕ} {u : Slot}

theorem slots_card (n : ℕ) :
    (slots n).card = ∑ p ∈ n.primeFactors, n.factorization p * (p-1) := by
  rw [slots,card_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    rw [card_image_of_injective _ (fun x y h => by simpa using h),card_product,card_range,card_range]
  · intro i _ k _ h
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    obtain ⟨b,_,he⟩ := mem_image.mp hv
    exact h (congrArg Prod.fst he.symm)

theorem slot_spec (hu : u ∈ slots n) : legal u ∧ value u ∣ n := by
  obtain ⟨p,hp,h⟩ := mem_biUnion.mp hu
  obtain ⟨⟨j,t⟩,ht,rfl⟩ := mem_image.mp h
  obtain ⟨hj,ht⟩ := mem_product.mp ht
  have hpr := Nat.prime_of_mem_primeFactors hp
  exact ⟨⟨hpr,mem_range.mp ht⟩,(hpr.pow_dvd_iff_le_factorization
    (Nat.mem_primeFactors.mp hp).2.2).mpr (mem_range.mp hj)⟩

theorem avoids_lcm (hp : p.Prime) (ha : ¬ p^(j+1) ∣ a) (hb : ¬ p^(j+1) ∣ b) :
    ¬ p^(j+1) ∣ Nat.lcm a b := by
  have ha' : a ≠ 0 := by rintro rfl; simp at ha
  have hb' : b ≠ 0 := by rintro rfl; simp at hb
  rw [hp.pow_dvd_iff_le_factorization ha'] at ha
  rw [hp.pow_dvd_iff_le_factorization hb'] at hb
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha' hb'),
    Nat.factorization_lcm ha' hb',Finsupp.sup_apply]
  omega

theorem avoids_lcm_set {ι : Type} {I : Finset ι} {g : ι → ℕ}
    (hp : p.Prime) (h : ∀ i ∈ I, ¬ p^(j+1) ∣ g i) :
    ¬ p^(j+1) ∣ I.lcm g := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [lcm_empty]
    intro hd
    have hu := Nat.le_of_dvd one_pos ((dvd_pow_self p (Nat.succ_ne_zero j)).trans hd)
    exact hp.one_lt.not_ge hu
  | @insert i I hi ih =>
    rw [lcm_insert]
    exact avoids_lcm hp (h i (mem_insert_self _ _)) (ih fun k hk => h _ (mem_insert_of_mem hk))

theorem power_separate (hp : p.Prime) (hu : legal u) (hj : u.2.1 ≤ j)
    (hne : u.1 ≠ p ∨ u.2.1 ≠ j) : ¬ p^(j+1) ∣ value u := by
  intro hd
  have hv := hp.dvd_of_dvd_pow ((dvd_pow_self p (Nat.succ_ne_zero j)).trans hd)
  have he := (Nat.prime_dvd_prime_iff_eq hp hu.1).mp hv
  rw [value,←he,Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hd
  exact (hne.resolve_left (not_not.mpr he.symm)) (by omega)

theorem digit_injective {L x : ℕ} (hp : p.Prime) (hl : ¬ p^(j+1) ∣ L)
    (ha : a < p) (hb : b < p)
    (he : x + a*L ≡ x + b*L [MOD p^(j+1)]) : a = b := by
  have ht (a b : ℕ) (hab : a < b) (hb : b < p)
      (he : x+a*L ≡ x+b*L [MOD p^(j+1)]) : False := by
    have hu := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right L hab.le)).mp
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl x) he)
    rw [←Nat.sub_mul] at hu
    exact hl (((hp.coprime_iff_not_dvd.mpr fun hd =>
      (Nat.le_of_dvd (show 0 < b-a by omega) hd).not_gt (by omega)).pow_left _).dvd_of_dvd_mul_left hu)
  rcases lt_trichotomy a b with h|h|h
  · exact (ht a b h hb he).elim
  · exact h
  · exact (ht b a h ha he.symm).elim

theorem avoid_residues {ι : Type} (I : Finset ι) (g : ι → ℕ) (x : ℕ)
    {L : ℕ} (hp : p.Prime) (hl : ¬ p^(j+1) ∣ L) (hI : I.card < p) :
    ∃ a < p, ∀ i ∈ I, ¬ x + a*L ≡ g i [MOD p^(j+1)] := by
  by_contra! h
  choose f hf he using h
  let u : Fin p → I := fun a => ⟨f a a.isLt,hf a a.isLt⟩
  have hu : Function.Injective u := by
    intro a b hab
    apply Fin.ext
    apply digit_injective hp hl a.isLt b.isLt (x := x)
    have he' : f a a.isLt = f b b.isLt := congrArg Subtype.val hab
    exact (he a a.isLt).trans (by rw [he']; exact (he b b.isLt).symm)
  have hk := Fintype.card_le_of_injective u hu
  simp only [Fintype.card_fin,Fintype.card_coe] at hk
  exact hI.not_ge hk


theorem avoid_matched {ι : Type} (I : Finset ι) (f : ι → Slot) (g : ι → ℕ)
    (hf : Function.Injective f) (hl : ∀ i ∈ I, legal (f i))
    {U : ℕ} (hu : ∀ i ∈ I, ¬ value (f i) ∣ U) (x : ℕ) :
    ∃ y, y ≡ x [MOD U] ∧ ∀ i ∈ I, ¬ y ≡ g i [MOD value (f i)] := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with he|hne
    · exact ⟨x,Nat.ModEq.refl _,by simp [he]⟩
    obtain ⟨i,hi,hmax⟩ := exists_max_image I (fun k => (f k).2.1) hne
    let p := (f i).1
    let j := (f i).2.1
    let A := I.filter (fun k => (f k).1 = p ∧ (f k).2.1 = j)
    let B := I \ A
    have hiA : i ∈ A := mem_filter.mpr ⟨hi,rfl,rfl⟩
    have hB : B ⊂ I := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hi)).2 hiA⟩
    obtain ⟨y,hy,hv⟩ := ih B hB (fun k hk => hl k (hB.1 hk))
      (fun k hk => hu k (hB.1 hk))
    have hp : p.Prime := (hl i hi).1
    let L := Nat.lcm U (B.lcm fun k => value (f k))
    have hL : ¬ p^(j+1) ∣ L := by
      refine avoids_lcm hp (hu i hi) (avoids_lcm_set hp fun k hk => ?_)
      have hki := hB.1 hk
      apply power_separate hp (hl k hki) (hmax k hki)
      by_contra! hn
      exact (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨hki,hn⟩)
    have hA : A.card < p := by
      have hi : Set.InjOn (fun k => (f k).2.2) (↑A : Set ι) := by
        intro k hk t ht he
        obtain ⟨_,e₁,e₂⟩ := mem_filter.mp hk
        obtain ⟨_,e₃,e₄⟩ := mem_filter.mp ht
        exact hf (Prod.ext (e₁.trans e₃.symm) (Prod.ext (e₂.trans e₄.symm) he))
      have hb := card_le_card_of_injOn (s := A) (t := range (p-1)) (fun k => (f k).2.2)
        (fun k hk => mem_range.mpr (by
          obtain ⟨hk,hpk,_⟩ := mem_filter.mp hk
          rw [←hpk]; exact (hl k hk).2)) hi
      rw [card_range] at hb
      have := hp.pos
      omega
    obtain ⟨a,ha,hn⟩ := avoid_residues A g y hp hL hA
    have step (M : ℕ) (hm : M ∣ L) : y+a*L ≡ y [MOD M] := by
      have he : a*L ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hm a)
      simpa using (Nat.ModEq.refl y).add he
    refine ⟨y+a*L,(step U (Nat.dvd_lcm_left _ _)).trans hy,fun k hk => ?_⟩
    by_cases he : k ∈ A
    · obtain ⟨_,hpk,hjk⟩ := mem_filter.mp he
      rw [value,hpk,hjk]
      exact hn k he
    · have hb : k ∈ B := mem_sdiff.mpr ⟨hk,he⟩
      have hd : value (f k) ∣ L := (dvd_lcm (f := fun k => value (f k)) hb).trans
        (Nat.dvd_lcm_right _ _)
      exact fun h => hv k hb ((step _ hd).symm.trans h)

end Early.Cover
