import Early.CoverNode

/-! The capacity test of §3, before all moduli have been chosen.
Among subsets of k remaining moduli the k smallest entries have
the largest sum of reciprocals. -/
open Finset
namespace Early.Cover.Table

structure Legal (M : ℕ) (ms : List ℕ) : Prop where
  sorted : ms.Pairwise (· < ·)
  entries : ∀ m ∈ ms, 2 ≤ m ∧ m ∣ M

variable {M m k : ℕ} {ms : List ℕ} {s : Node} {L : Finset ℕ} {S : System}

theorem mem_mods (hm : 0 < M) : m ∈ mods M ↔ 2 ≤ m ∧ m ∣ M := by
  simp only [mods,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,←Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun h => h.2,fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm h.2),h⟩⟩

theorem mods_legal (hm : 0 < M) : Legal M (mods M) :=
  ⟨List.pairwise_lt_range.filter _,fun _ h => (mem_mods hm).mp h⟩

theorem Legal.tail (h : Legal M (m::ms)) : Legal M ms :=
  ⟨(List.pairwise_cons.mp h.sorted).2,fun _ hd => h.entries _ (List.mem_cons_of_mem m hd)⟩

theorem Legal.fresh (h : Legal M (m::ms)) : m ∉ ms :=
  fun h' => lt_irrefl _ ((List.pairwise_cons.mp h.sorted).1 m h')

theorem Legal.sum_le (h : Legal M ms) (hs : L ⊆ ms.toFinset) :
    ∑ d ∈ L, M/d ≤ remaining M (ms.take L.card) := by
  induction ms generalizing L with
  | nil =>
    have he : L = ∅ := by simpa using hs
    simp [he,remaining]
  | cons m ms ih =>
    rcases L.eq_empty_or_nonempty with rfl|hn
    · simp [remaining]
    have hd : ∃ d ∈ L, L.erase d ⊆ ms.toFinset := by
      by_cases hm : m ∈ L
      · refine ⟨m,hm,fun d hd => ?_⟩
        obtain ⟨hne,hL⟩ := mem_erase.mp hd
        exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hs hL))).resolve_left hne)
      · obtain ⟨d,hd⟩ := hn
        refine ⟨d,hd,fun e he => ?_⟩
        have hu := (mem_erase.mp he).2
        exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hs hu))).resolve_left
          (fun h => hm (h ▸ hu)))
    obtain ⟨d,hd,he⟩ := hd
    have hm : m ≤ d := by
      rcases List.mem_cons.mp (List.mem_toFinset.mp (hs hd)) with rfl|ht
      · exact le_rfl
      · exact ((List.pairwise_cons.mp h.sorted).1 d ht).le
    have hp := (h.entries m (List.mem_cons_self ..)).1
    have hl : M/d ≤ M/m := Nat.div_le_div_left hm (by omega)
    have hk : L.card = (L.erase d).card+1 :=
      (card_erase_add_one hd).symm
    rw [←add_sum_erase L (fun d => M/d) hd,hk,List.take_succ_cons]
    simpa [remaining] using Nat.add_le_add hl (ih h.tail he)

theorem Well.active (hw : Well M s) (h : Legal M ms) (hu : s.sys ⊆ S)
    (ht : ∀ c ∈ S, c ∉ s.sys → c.2 ∈ ms) (hv : Valid S) (hd : Distinct S)
    (hc : Covers S) (hp : period S = M) (hk : S.card = s.sys.card+k) :
    Table.active M k ms s ∧ k ≤ ms.length := by
  let T := S \ s.sys
  let F := fun c => (range M).filter (fun x => Meets x c)
  have hs : T ⊆ S := sdiff_subset
  have hn : (T.image Prod.snd).card = k := by
    rw [card_image_of_injOn (hd.mono hs),card_sdiff_of_subset hu,hk,Nat.add_sub_cancel_left]
  have he : T.image Prod.snd ⊆ ms.toFinset := by
    intro d hd
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
    exact List.mem_toFinset.mpr (ht c (hs hc) (mem_sdiff.mp hc).2)
  have hl := h.sum_le he
  rw [hn,sum_image (hd.mono hs)] at hl
  refine ⟨?_,by rw [←hn]; exact (card_le_card he).trans (List.toFinset_card_le ms)⟩
  have hx : (Table.rows M s.holes).toFinset ⊆ T.biUnion F := by
    intro x hx
    obtain ⟨hm,ho⟩ := (hw.rows.2 x).mp (List.mem_toFinset.mp hx)
    obtain ⟨c,hc,he⟩ := hc x
    exact mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨hc,fun ht => ho ⟨c,ht,he⟩⟩,
      mem_filter.mpr ⟨mem_range.mpr hm,he⟩⟩
  rw [Table.active,decide_eq_true_eq,←List.toFinset_card_of_nodup hw.rows.1]
  refine ((card_le_card hx).trans card_biUnion_le).trans (le_trans ?_ hl)
  exact le_of_eq (sum_congr rfl fun c hc =>
    class_card (by have := hv _ (hs hc); omega) (hv _ (hs hc)).2 (hp ▸ divides_period (hs hc)))

end Early.Cover.Table
