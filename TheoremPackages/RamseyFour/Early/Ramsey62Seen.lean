import Early.Ramsey62Pentagon
import Early.Ramsey62Placements

/-! A critical neighborhood containing two pentagons determines every
edge between them. Its word keeps the type of the containing template. -/

open Finset
namespace Early.Ramsey.FKR
variable {c : Host} {i : C} {x y : V} {φ : D ↪ C} {t u : Bool} {p q : P} {j : D}
  {L : Chart c i x φ t} {R : Chart c i y φ u}

lemma Good.two_large (h : Good c) (L : Chart c i x φ t) (p : P) :
    Two (fun j => 15 ≤ deg c (φ j) (L.v p)) := by
  have aux (a b : D) (ne : a ≠ b) (ha : deg c (φ a) (L.v p) < 15) :
      15 ≤ deg c (φ b) (L.v p) := by
    by_contra! hb
    exact ne (φ.injective (h.low_unique (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb)))
  by_cases h₀ : deg c (φ 0) (L.v p) < 15
  · exact .inr (.inr ⟨aux _ _ (by decide) h₀,aux _ _ (by decide) h₀⟩)
  by_cases h₁ : deg c (φ 1) (L.v p) < 15
  · exact .inr (.inl ⟨le_of_not_gt h₀,aux _ _ (by decide) h₁⟩)
  exact .inl ⟨le_of_not_gt h₀,le_of_not_gt h₁⟩

lemma Two.imp {f g : D → Prop} (h : Two f) (hp : ∀ j, f j → g j) : Two g := by
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨hp _ a,hp _ b⟩
  · exact .inr (.inl ⟨hp _ a,hp _ b⟩)
  exact .inr (.inr ⟨hp _ a,hp _ b⟩)

lemma left_eligible (h : Good c) (hc : Catalog c) (hxy : Pair c i x y)
    (L : Chart c i x φ t) (R : Chart c i y φ u) : Eligible t (leftSet L y) := by
  have ht : (leftSet L y).card = (A c i x y).card := by
    rw [← left_image L, card_image_of_injective _ L.inj]
  refine ⟨ht.symm ▸ hxy.three,ht.symm ▸ h.overlap_le hxy.ne,?_⟩
  intro p hp
  obtain ⟨q,hq⟩ := (R.range _).mp ((mem_leftSet L p).mp hp)
  apply (h.two_large L p).imp
  intro j hj
  obtain ⟨d,hf⟩ := hc hj
  obtain ⟨f,he⟩ := hf.align (ringPal_avoids L.colors j)
  have ha : Aligned c (L.v p) L.colors j d f := he
  rw [pent_overlap_card L R rfl hq j f]
  exact pent_valid (fiveMap_pent L rfl ha) (fiveMap_pent R hq ha)

def shade (j : D) (k : C) := project j ⟨k.val%3,Nat.mod_lt _ (by decide)⟩

def Seen (L : Chart c i x φ t) (R : Chart c i y φ u) (r : P × P) (j : D) (w : ℕ) : Prop :=
  ∀ a b : K, let z := pt L r.1 j a; let z' := pt R r.2 j b
    (pixel w a b = 3 ↔ z = z') ∧
    (pixel w a b ≠ 3 → c z z' = paint i φ (shade j (pixel w a b)))

lemma Catalog.seen (hc : Catalog c) (hpq : L.v p = R.v q)
    (hj : 15 ≤ deg c (φ j) (L.v p)) :
    ∃ d, (d = true → Twisted c (φ j) (L.v p)) ∧ ∃ w ∈ words d, Seen L R (p,q) j w := by
  obtain ⟨d,hf,ht⟩ := hc.preferred hj
  obtain ⟨f,he⟩ := hf.align (ringPal_avoids L.colors j)
  have ha : Aligned c (L.v p) L.colors j d f := he
  obtain ⟨w,hw,hw'⟩ := pent_cover (fiveMap_pent L rfl ha) (fiveMap_pent R hpq.symm ha)
  refine ⟨d,ht,w,hw,?_⟩
  intro a b
  let l := fiveMap L (p:=p) rfl j a
  let r := fiveMap R hpq.symm j b
  change (pixel w a b = 3 ↔ l.val = r.val) ∧
    (pixel w a b ≠ 3 → c l.val r.val = paint i φ (shade j (pixel w a b)))
  have hd : pixel w a b = if f l = f r then 3 else (table d (f l) (f r)).castSucc := hw' a b
  by_cases e : l = r
  · rw [hd,if_pos (congrArg f e)]
    exact ⟨iff_of_true rfl (congrArg Subtype.val e),fun h => (h rfl).elim⟩
  rw [hd,if_neg (f.injective.ne e)]
  have hne : ∀ z : D, z.castSucc ≠ (3:C) := by decide
  refine ⟨iff_of_false (hne _) (fun eq => e (Subtype.ext eq)),fun _ => ?_⟩
  rw [he _ _ e]
  have hs (a : D) : shade j a.castSucc = project j a := by
    unfold shade
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt a.isLt)
  rw [hs]
  rfl

end Early.Ramsey.FKR
