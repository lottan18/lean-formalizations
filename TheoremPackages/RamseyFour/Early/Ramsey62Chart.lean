import Early.Ramsey62Local
import Early.Ramsey62Cover
import Early.Ramsey62Word

/-! Coordinates on critical neighborhoods, with the chosen order of colors.
Relabeling is done in the templates, keeping every vertex of the host fixed. -/

open Finset
namespace Early.Ramsey.FKR
variable {c : Host} {i : C} {x y : V} {φ ψ : D ↪ C} {t u : Bool}

def Catalog (c : Host) : Prop := ∀ ⦃i x⦄, 15 ≤ deg c i x → ∃ t, Fits c i x t

lemma palette_onto (hφ : ∀ j, φ j ≠ i) {z : C} (h : z ≠ i) : ∃ j, φ j = z := by
  have he : univ.image φ = univ.erase i := by
    refine eq_of_subset_of_card_le ?_ ?_
    · rintro a ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact mem_erase.mpr ⟨hφ j,mem_univ _⟩
    rw [card_image_of_injective _ φ.injective,card_erase_of_mem (mem_univ _),
      card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  have hz : z ∈ univ.image φ := he.symm ▸ mem_erase.mpr ⟨h,mem_univ _⟩
  exact (mem_image.mp hz).imp fun _ hj => hj.2

lemma match_palette (hφ : ∀ j, φ j ≠ i) (hψ : ∀ j, ψ j ≠ i) :
    ∃ e, ∀ j, ψ (tone e j) = φ j := by
  choose π hπ using fun j => palette_onto hψ (hφ j)
  obtain ⟨e,he⟩ := tone_complete π (fun a b hab =>
    φ.injective (by rw [← hπ a,← hπ b,hab]))
  exact ⟨e,he ▸ hπ⟩

lemma Fits.align (hf : Fits c i x t) (hφ : ∀ j, φ j ≠ i) :
    ∃ f : ↥(N c i x) ↪ P, ∀ z w : N c i x, z ≠ w → c z w = φ (table t (f z) (f w)) := by
  obtain ⟨f,ψ,hψ,he⟩ := hf
  obtain ⟨e,hh⟩ := match_palette hψ hφ
  have h := (colorMap_ok t e).1
  refine ⟨⟨colorMap t e ∘ f,fun a b ha => f.injective (h.2.1 _ _ ha)⟩,?_⟩
  intro z w hzw
  change c z w = φ (table t (colorMap t e (f z)) (colorMap t e (f w)))
  rw [h.2.2 _ _ (f.injective.ne hzw),hh, he z w hzw]

lemma Catalog.preferred (hc : Catalog c) (hx : 15 ≤ deg c i x) :
    ∃ t, Fits c i x t ∧ (t = true → Twisted c i x) := by
  by_cases he : Fits c i x false
  · exact ⟨false,he,by simp⟩
  obtain ⟨t,h⟩ := hc hx
  exact ⟨t,h,fun _ => he⟩

structure Chart (c : Host) (i : C) (x : V) (φ : D ↪ C) (t : Bool) where
  v : P → V
  inj : Function.Injective v
  range : ∀ z, z ∈ N c i x ↔ ∃ p, v p = z
  colors : ∀ j, φ j ≠ i
  edge : ∀ p q, p ≠ q → c (v p) (v q) = φ (table t p q)
  twist : t = true ↔ Twisted c i x

lemma Catalog.chart (hc : Catalog c) (hx : deg c i x = 16) (hφ : ∀ j, φ j ≠ i) :
    ∃ t, Nonempty (Chart c i x φ t) := by
  obtain ⟨t,hf,ht⟩ := hc.preferred (i:=i) (x:=x) (by omega)
  obtain ⟨f,h⟩ := hf.align hφ
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective,by rw [Fintype.card_fin,Fintype.card_coe]; exact hx⟩
  let e := (Equiv.ofBijective f hb).symm
  refine ⟨t,⟨⟨fun p => (e p).val,fun _ _ he => e.injective (Subtype.ext he),?_,hφ,?_,⟨ht,?_⟩⟩⟩⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨p,hp⟩ := e.surjective ⟨z,hz⟩
      exact ⟨p,congrArg Subtype.val hp⟩
    rintro ⟨p,rfl⟩
    exact (e p).property
  · intro p q hpq
    have ev (r : P) : f (e r) = r := (Equiv.ofBijective f hb).apply_symm_apply _
    rw [h _ _ (e.injective.ne hpq),ev,ev]
  · intro h'
    cases t
    · exact False.elim (h' hf)
    rfl

lemma Chart.mem (L : Chart c i x φ t) (p : P) : L.v p ∈ N c i x :=
  (L.range _).mpr ⟨p,rfl⟩

def retone (φ : D ↪ C) (e : Hue) : D ↪ C :=
  ⟨φ ∘ tone e,fun _ _ h => (colorMap_ok false e).1.1 _ _ (φ.injective h)⟩

def Chart.change (L : Chart c i x φ t) {e : Hue} {f : P → P}
    (h : Action t (tone e) f) : Chart c i x (retone φ e) t where
  v := L.v ∘ f
  inj := fun _ _ he => h.2.1 _ _ (L.inj he)
  range z := by
    rw [L.range]
    constructor
    · rintro ⟨p,rfl⟩
      have hs : Function.Surjective f := Finite.surjective_of_injective (fun _ _ => h.2.1 _ _)
      obtain ⟨q,hq⟩ := hs p
      exact ⟨q,congrArg L.v hq⟩
    rintro ⟨q,rfl⟩
    exact ⟨f q,rfl⟩
  colors j := L.colors (tone e j)
  edge p q hpq := by
    rw [Function.comp_apply,Function.comp_apply,
      L.edge _ _ (fun he => hpq (h.2.1 _ _ he)), h.2.2 _ _ hpq]
    rfl
  twist := L.twist

def leftSet (L : Chart c i x φ t) (y : V) := univ.filter fun p => L.v p ∈ N c i y

@[simp] lemma mem_leftSet (L : Chart c i x φ t) (p : P) :
    p ∈ leftSet L y ↔ L.v p ∈ N c i y := by simp [leftSet]

lemma left_image (L : Chart c i x φ t) (y : V) :
    (leftSet L y).image L.v = A c i x y := by
  ext z
  rw [mem_image,A,mem_inter,L.range]
  simp only [mem_leftSet]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,rfl⟩,hp⟩
  rintro ⟨⟨p,rfl⟩,hp⟩
  exact ⟨p,hp,rfl⟩

end Early.Ramsey.FKR
