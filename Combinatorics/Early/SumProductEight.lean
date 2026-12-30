import Early.SumProductRapid
import Mathlib.Data.Finset.Sort

/-! Lemma 3.9. We use the very same 21 sums as Lemma 3.8.
If these exhaust the sumset, a₁+a₃ = 2a₂ and a₂+a₃ = a₁+a₄,
so the first four entries are in arithmetic progression. Testing
a₁+a₅, a₁+a₇ and the subsequent missing sums then gives a
contradiction by order alone. This replaces the final rational-root
case split and removes the rationality hypothesis. -/
open Finset
open scoped Pointwise
namespace Early.SumProduct

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {a b c d e f g h : K} {A : Finset K}

def terms (a b c d e f g h : K) : List K :=
  [a+a,b+a,b+b,d+a,d+b,d+c,d+d,f+a,f+b,f+c,f+d,f+e,f+f,
   h+a,h+b,h+c,h+d,h+e,h+f,h+g,h+h]

structure Spaced (a b c d e f g h : K) : Prop where
  pos : 0 < a
  ab : a < b
  bc : b < c
  cd : c < d
  de : d < e
  ef : e < f
  fg : f < g
  gh : g < h
  bd : 2*b ≤ d
  ce : 2*c ≤ e
  df : 2*d ≤ f
  eg : 2*e ≤ g
  fh : 2*f ≤ h

theorem Spaced.length (hs : Spaced a b c d e f g h) :
    (terms a b c d e f g h).toFinset.card = 21 := by
  obtain ⟨ha,hab,hbc,hcd,hde,hef,hfg,hgh,hbd,hce,hdf,heg,hfh⟩ := hs
  have ho : (terms a b c d e f g h).Pairwise (· < ·) := by
    simp only [terms,List.pairwise_cons_cons_iff_of_trans,List.pairwise_singleton,and_true]
    repeat' apply And.intro
    all_goals linarith
  rw [List.toFinset_card_of_nodup (ho.imp (fun h => h.ne))]
  rfl

set_option maxHeartbeats 2000000

theorem Spaced.first (hs : Spaced a b c d e f g h)
    (h₁ : c+a ∈ terms a b c d e f g h) (h₂ : c+b ∈ terms a b c d e f g h) :
    c=2*b-a ∧ d=3*b-2*a := by
  obtain ⟨ha,hab,hbc,hcd,hde,hef,hfg,hgh,hbd,hce,hdf,heg,hfh⟩ := hs
  have hc : c = 2*b-a := by
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at h₁
    rcases h₁ with hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz <;> linarith
  refine ⟨hc,?_⟩
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at h₂
  rcases h₂ with hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz <;> linarith


theorem Spaced.middle (hs : Spaced a b c d e f g h)
    (hc : c=2*b-a) (hd : d=3*b-2*a)
    (h₁ : e+a ∈ terms a b c d e f g h)
    (h₂ : e+b ∈ terms a b c d e f g h)
    (h₃ : e+c ∈ terms a b c d e f g h) :
    (e=5*b-4*a ∨ e=6*b-5*a) ∧ f=7*b-6*a := by
  obtain ⟨ha,hab,hbc,hcd,hde,hef,hfg,hgh,hbd,hce,hdf,heg,hfh⟩ := hs
  have he : e=5*b-4*a ∨ e=6*b-5*a := by
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at h₁
    rcases h₁ with hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz
    all_goals first | left; linarith | right; linarith
  have ht : 7*b-5*a ∈ terms a b c d e f g h := by
    rcases he with he|he
    · rw [show 7*b-5*a=e+c by linarith]; exact h₃
    · rw [show 7*b-5*a=e+b by linarith]; exact h₂
  refine ⟨he,?_⟩
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz <;> linarith


theorem Spaced.seventh (hs : Spaced a b c d e f g h)
    (hc : c=2*b-a) (hd : d=3*b-2*a)
    (he : e=5*b-4*a ∨ e=6*b-5*a) (hf : f=7*b-6*a)
    (h₁ : g+a ∈ terms a b c d e f g h)
    (h₂ : g+b ∈ terms a b c d e f g h) :
    g=13*b-12*a ∨ g=14*b-13*a := by
  obtain ⟨ha,hab,hbc,hcd,hde,hef,hfg,hgh,hbd,hce,hdf,heg,hfh⟩ := hs
  have hel : 5*b-4*a ≤ e := by rcases he with he|he <;> linarith
  have hg : g=f+e-a ∨ g=2*f-a := by
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at h₁
    rcases h₁ with hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz
    all_goals first | left; linarith | right; linarith
  rcases hg with hg|hg
  · rcases he with he|he
    · exfalso
      simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at h₂
      rcases h₂ with hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz <;> linarith
    · left; linarith
  · right; linarith

theorem Spaced.last (hs : Spaced a b c d e f g h)
    (hc : c=2*b-a) (hf : f=7*b-6*a)
    (hg : g=13*b-12*a ∨ g=14*b-13*a)
    (h₁ : g+b ∈ terms a b c d e f g h)
    (h₂ : g+c ∈ terms a b c d e f g h)
    (h₃ : g+g ∈ terms a b c d e f g h) : False := by
  obtain ⟨ha,hab,hbc,hcd,hde,hef,hfg,hgh,hbd,hce,hdf,heg,hfh⟩ := hs
  have ht : 15*b-13*a ∈ terms a b c d e f g h := by
    rcases hg with hg|hg
    · rw [show 15*b-13*a=g+c by linarith]; exact h₂
    · rw [show 15*b-13*a=g+b by linarith]; exact h₁
  have hh : h=15*b-14*a := by
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz <;> linarith
  have hgl : 13*b-12*a ≤ g := by rcases hg with hg|hg <;> linarith
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at h₃
  rcases h₃ with hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz <;> linarith

end Early.SumProduct
