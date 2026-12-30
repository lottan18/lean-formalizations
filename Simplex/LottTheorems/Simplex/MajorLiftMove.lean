import LottTheorems.Simplex.MajorLiftInput

/-! Exact finite reindexing of the smoothed records including truncation to [2N]^d. -/
namespace LottTheorems.Simplex
open Finset
open scoped Classical
noncomputable section

abbrev MajorShift (d ℓ q : ℕ) := (Fin d → Fin ℓ) × (Fin d → Fin q)

def majorMove {d N q ℓ : ℕ} [NeZero q] (hs : q*ℓ ≤ N) (z : ↥(box d N))
    (t : MajorShift d ℓ q) : MajorRecord d (2*N) q :=
  let u := residueLift d q (fun k => z.val k + (q:ℤ)*(t.1 k:ℤ), t.2)
  (⟨u.1,mem_box.mpr fun k => by
    have hk := mem_box.mp (translated_record_mem_box z.property t.1 t.2) k
    change 1 ≤ z.val k + (q:ℤ)*(t.1 k:ℤ) + (t.2 k:ℤ) ∧
      z.val k + (q:ℤ)*(t.1 k:ℤ) + (t.2 k:ℤ) ≤ ((2*N:ℕ):ℤ)
    omega⟩,u.2)

theorem majorMove_residue {d N q ℓ : ℕ} [NeZero q] (hs : q*ℓ ≤ N) (z : ↥(box d N))
    (t : MajorShift d ℓ q) :
    (majorMove hs z t).2 = fun k => (z.val k : ZMod q) := by
  funext k
  change ((z.val k + (q:ℤ)*(t.1 k:ℤ) : ℤ) : ZMod q) = _
  simp

def majorRem {d P q : ℕ} [NeZero q] (x : MajorRecord d P q) : Fin d → Fin q :=
  ((residueLift d q).symm (x.1.val,x.2)).2

theorem majorMove_inv {d N q ℓ : ℕ} [NeZero q] (hs : q*ℓ ≤ N) (z : ↥(box d N))
    (t : MajorShift d ℓ q) :
    majorSource q (majorBase (majorMove hs z t)) t.1 = z.val ∧
      majorRem (majorMove hs z t) = t.2 := by
  have hh := (residueLift d q).symm_apply_apply
    (fun k => z.val k + (q:ℤ)*(t.1 k:ℤ), t.2)
  have he : majorBase (majorMove hs z t) = fun k => z.val k + (q:ℤ)*(t.1 k:ℤ) :=
    congrArg Prod.fst hh
  have hr : majorRem (majorMove hs z t) = t.2 := congrArg Prod.snd hh
  refine ⟨?_,hr⟩
  rw [he]
  funext k
  simp only [majorSource,add_sub_cancel_right]

theorem majorMove_surj {d N q ℓ : ℕ} [NeZero q] (hs : q*ℓ ≤ N) (x : MajorRecord d (2*N) q)
    (h : Fin d → Fin ℓ) (hz : majorSource q (majorBase x) h ∈ box d N) :
    majorMove hs ⟨_,hz⟩ (h,majorRem x) = x := by
  let z := (⟨_,hz⟩ : ↥(box d N))
  have he : (fun k => z.val k + (q:ℤ)*(h k:ℤ)) = majorBase x := by
    funext k
    simp only [z,majorSource,sub_add_cancel]
  have hu : residueLift d q (fun k => z.val k + (q:ℤ)*(h k:ℤ),majorRem x) = (x.1.val,x.2) := by
    rw [he]
    exact (residueLift d q).apply_symm_apply (x.1.val,x.2)
  have hu₁ := congrArg Prod.fst hu
  have hu₂ := congrArg Prod.snd hu
  exact Prod.ext (Subtype.ext hu₁) hu₂

def majorMoveAll {K d N q ℓ : ℕ} [NeZero q] (hs : q*ℓ ≤ N)
    (p : (Fin K → ↥(box d N)) × (Fin K → MajorShift d ℓ q)) :
    (Fin K → MajorRecord d (2*N) q) × (Fin K → Fin d → Fin ℓ) :=
  (fun i => majorMove hs (p.1 i) (p.2 i), fun i => (p.2 i).1)

theorem majorMoveAll_inj {K d N q ℓ : ℕ} [NeZero q] (hs : q*ℓ ≤ N) :
    Function.Injective (majorMoveAll (K:=K) (d:=d) hs) := by
  intro x y he
  have hu (i) : majorMove hs (x.1 i) (x.2 i) = majorMove hs (y.1 i) (y.2 i) :=
    congrFun (congrArg Prod.fst he) i
  have hh (i) : (x.2 i).1 = (y.2 i).1 := congrFun (congrArg Prod.snd he) i
  apply Prod.ext <;> funext i
  · apply Subtype.ext
    exact (majorMove_inv hs (x.1 i) (x.2 i)).1.symm.trans
      (by rw [hu,hh]; exact (majorMove_inv hs (y.1 i) (y.2 i)).1)
  · exact Prod.ext (hh i) ((majorMove_inv hs (x.1 i) (x.2 i)).2.symm.trans
      (by rw [hu]; exact (majorMove_inv hs (y.1 i) (y.2 i)).2))

theorem majorMoveAll_surj {K d N q ℓ : ℕ} [NeZero q] (hs : q*ℓ ≤ N)
    (x : (Fin K → MajorRecord d (2*N) q) × (Fin K → Fin d → Fin ℓ))
    (hz : ∀ i, majorSource q (majorBase (x.1 i)) (x.2 i) ∈ box d N) :
    x ∈ Set.range (majorMoveAll hs) := by
  refine ⟨(fun i => ⟨_,hz i⟩,fun i => (x.2 i,majorRem (x.1 i))), Prod.ext ?_ rfl⟩
  exact funext fun i => majorMove_surj hs (x.1 i) (x.2 i) (hz i)

/-- The phase can be arbitrary on all K records. All omitted terms have at least
one zero input after truncation. -/
theorem majorMoveAll_sum {K d N q ℓ : ℕ} [NeZero q] (hs : q*ℓ ≤ N)
    (G : (Fin K → MajorRecord d (2*N) q) → ℂ) (F : Fin K → Point d → ℝ) :
    (∑ x : Fin K → MajorRecord d (2*N) q, ∑ h : Fin K → Fin d → Fin ℓ,
      G x * ∏ i, (majorZero N (F i) (majorSource q (majorBase (x i)) (h i)):ℂ)) =
    ∑ z : Fin K → ↥(box d N), ∑ t : Fin K → MajorShift d ℓ q,
      G (fun i => majorMove hs (z i) (t i)) * ∏ i, (F i (z i).val:ℂ) := by
  symm
  rw [← Fintype.sum_prod_type' (fun (z : Fin K → ↥(box d N)) (t : Fin K → MajorShift d ℓ q) => G (fun i => majorMove hs (z i) (t i)) *
        ∏ i, (F i (z i).val:ℂ)),
      ← Fintype.sum_prod_type' (fun (x : Fin K → MajorRecord d (2*N) q) (h : Fin K → Fin d → Fin ℓ) => G x *
        ∏ i, (majorZero N (F i) (majorSource q (majorBase (x i)) (h i)):ℂ))]
  apply Fintype.sum_of_injective _ (majorMoveAll_inj hs)
  · intro x hx
    have hn := mt (majorMoveAll_surj hs x) hx
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    rw [prod_eq_zero (mem_univ i) (by simp [majorZero,hi]),mul_zero]
  · intro x
    simp only [majorMoveAll,(majorMove_inv hs _ _).1,majorZero,Subtype.property,ite_true]

end
end LottTheorems.Simplex
