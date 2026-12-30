import Early.Ramsey62Ring

/-! Comparing the two pentagons at a vertex of an attaching set. -/

open Finset
namespace Early.Ramsey.FKR
variable {c : Host} {i : C} {x y z : V} {φ : D ↪ C} {t u d : Bool} {p q : P} {j : D}

def pt (L : Chart c i x φ t) (p : P) (j : D) (k : K) := L.v (ringPos t p j k)

lemma pt_mem (L : Chart c i x φ t) (hp : L.v p = z) (j : D) (k : K) :
    pt L p j k ∈ N c (φ j) z := by
  obtain ⟨hne,he⟩ := mem_line.mp (ringPos_mem t p j k)
  rw [← hp,mem_N,pt,L.edge _ _ hne,he]
  exact ⟨L.inj.ne hne,rfl⟩

def fiveMap (L : Chart c i x φ t) (hp : L.v p = z) (j : D) (k : K) :
    ↥(N c (φ j) z) := ⟨pt L p j k, pt_mem L hp j k⟩

lemma pt_inj (L : Chart c i x φ t) (p : P) (j : D) : Function.Injective (pt L p j) :=
  L.inj.comp (ringPos_inj _ _ _)

lemma pt_range (L : Chart c i x φ t) (hp : L.v p = z) (j : D) :
    univ.image (pt L p j) = N c i x ∩ N c (φ j) z := by
  ext w
  rw [mem_image,mem_inter]
  constructor
  · rintro ⟨k,_,rfl⟩
    exact ⟨L.mem _,pt_mem L hp j k⟩
  rintro ⟨hw,hz⟩
  obtain ⟨r,rfl⟩ := (L.range _).mp hw
  rw [← hp,mem_N] at hz
  have hne : p ≠ r := fun e => hz.1 (congrArg L.v e)
  have hr : r ∈ (line t p j).toFinset := List.mem_toFinset.mpr (mem_line.mpr
    ⟨hne,φ.injective ((L.edge p r hne).symm.trans hz.2)⟩)
  rw [← ringPos_range] at hr
  obtain ⟨k,hk,hkr⟩ := mem_image.mp hr
  exact ⟨k,hk,congrArg L.v hkr⟩

def Aligned (c : Host) (z : V) {i : C} {φ : D ↪ C} (hp : ∀ j, φ j ≠ i) (j : D)
    (d : Bool) (f : ↥(N c (φ j) z) ↪ P) : Prop :=
  ∀ r s : N c (φ j) z, r ≠ s → c r s = ringPal hp j (table d (f r) (f s))

lemma fiveMap_pent (L : Chart c i x φ t) (hp : L.v p = z)
    {f : ↥(N c (φ j) z) ↪ P} (hf : Aligned c z L.colors j d f) :
    Pent d (f ∘ fiveMap L hp j) := by
  have inj : Function.Injective (fiveMap L hp j) :=
    fun _ _ h => pt_inj L p j (congrArg Subtype.val h)
  refine ⟨f.injective.comp inj,?_⟩
  intro k l hkl
  apply (ringPal L.colors j).injective
  rw [Function.comp_apply,Function.comp_apply,← hf _ _ (inj.ne hkl)]
  change c (L.v _) (L.v _) = paint i φ (project j (edge5 k l))
  rw [L.edge _ _ ((ringPos_inj t p j).ne hkl),← ringPos_edges t p j k l hkl,paint_cast]

lemma pent_overlap_card (L : Chart c i x φ t) (R : Chart c i y φ u)
    (hp : L.v p = z) (hq : R.v q = z) (j : D) (f : ↥(N c (φ j) z) ↪ P) :
    (leftSet L y ∩ (line t p j).toFinset).card =
      (univ.image (f ∘ fiveMap L hp j) ∩ univ.image (f ∘ fiveMap R hq j)).card := by
  let fv := @Subtype.val V (fun v => v ∈ N c (φ j) z)
  have hi : Function.Injective fv := fun _ _ e => Subtype.ext e
  rw [← image_image,← image_image,← image_inter _ _ f.injective,card_image_of_injective _ f.injective,
      ← card_image_of_injective _ hi, image_inter _ _ hi, image_image, image_image]
  change _ = (univ.image (pt L p j) ∩ univ.image (pt R q j)).card
  rw [pt_range L hp,pt_range R hq,← card_image_of_injective _ L.inj,
    image_inter _ _ L.inj,left_image,← ringPos_range,image_image]
  change (A c i x y ∩ univ.image (pt L p j)).card = _
  rw [pt_range L hp,A]
  congr 1
  ext w
  simp only [mem_inter]
  constructor
  · exact fun h => ⟨h.2,h.1.2,h.2.2⟩
  exact fun h => ⟨⟨h.1.1,h.2.1⟩,h.1⟩

end Early.Ramsey.FKR
