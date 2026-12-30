import Early.CoverRows
import Early.CoverSlice

/-! From an actual covering to a successful plan for the partition test.
Every occurrence of m may be spent at most once. This also allows the
one repeated modulus used after eliminating a prime factor. -/
open Finset
namespace Early.Cover

def schedule (D U : ℕ) : ℕ → List Event → Bool
  | _, [] => true
  | w, (m,v)::es =>
      if m = 0 then v == 0 && schedule D U (w+w) es
      else m.gcd D == w && v == U/(m/w) && schedule D U w es

def Available (S : System) (es : List Event) :=
  ∀ m, (S.filter fun c => c.2 = m).card ≤ (es.map Prod.fst).count m

def CoversRows (D U w : ℕ) (f : ℕ → ℕ) (S : System) :=
  ∀ x, f (x%w) ≤ ∑ c ∈ S, credit D U x c

variable {S : System} {es : List Event} {m v D U w : ℕ} {c : Class}
  {f : ℕ → ℕ} {A : Rows}

theorem Available.skip (h : Available S ((m,v)::es)) (hm : ∀ c ∈ S, c.2 ≠ m) :
    Available S es := by
  intro n
  by_cases hn : m = n
  · subst n
    rw [filter_eq_empty_iff.mpr hm]
    simp
  · simpa [List.count_cons_of_ne hn] using h n

theorem Available.erase (h : Available S ((m,v)::es)) (hc : c ∈ S) (he : c.2 = m) :
    Available (S.erase c) es := by
  intro n
  rw [filter_erase]
  by_cases hn : m = n
  · subst n
    rw [card_erase_of_mem (mem_filter.mpr ⟨hc,he⟩)]
    have hu := h m
    rw [List.map_cons,List.count_cons_self] at hu
    omega
  · exact card_erase_le.trans (by simpa [List.count_cons_of_ne hn] using h n)

theorem CoversRows.split (h : CoversRows D U w f S) :
    CoversRows D U (w+w) (fun i => f (i%w)) S := by
  intro x
  simpa only [Nat.mod_mod_of_dvd x (dvd_add dvd_rfl dvd_rfl)] using h x

theorem CoversRows.erase (h : CoversRows D U w f S) (hc : c ∈ S)
    (hd : c.2.gcd D = w) (hv : v = U / (c.2/w)) :
    CoversRows D U w (charge f (c.1%w) v) (S.erase c) := by
  intro x
  have hu := h x
  rw [←add_sum_erase _ _ hc,credit,hd,←hv] at hu
  unfold charge
  split <;> split at hu <;> omega

theorem schedule_complete (hw : 0 < w) (hv : Valid S) (ha : Available S es)
    (hs : schedule D U w es) (hf : CoversRows D U w f S) (hA : A.Perm (rows w f)) :
    ∃ C, Plan es A C ∧ C.length ≤ S.card ∧ (C.length = S.card → ∀ c ∈ S, c.2 ∈ C) := by
  induction es generalizing A S w f with
  | nil =>
    have he : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro c hc
      have ht := card_pos.mpr (show (S.filter (fun x => x.2 = c.2)).Nonempty from
        ⟨c,mem_filter.mpr ⟨hc,rfl⟩⟩)
      exact (not_le.mpr ht) (by simpa using ha c.2)
    subst S
    have hz := rows_done (w := w) (f := f) (by simpa [CoversRows] using hf)
    rw [hz] at hA
    rw [hA.eq_nil]
    exact ⟨[],Plan.done,by simp⟩
  | cons e es ih =>
    obtain ⟨m,v⟩ := e
    rw [schedule] at hs
    split at hs
    next hm =>
      obtain ⟨hv',hs⟩ := Bool.and_eq_true_iff.mp hs
      have he : v=0 := beq_iff_eq.mp hv'
      subst v m
      have he := ha.skip (fun c hc => by have := hv c hc; omega)
      obtain ⟨C,hC,hk,hg⟩ := ih (Nat.add_pos_left hw _) hv he hs hf.split
        (by rw [rows_split]; exact hA.append hA : (A++A).Perm _)
      exact ⟨C,Plan.split hC,hk,hg⟩
    next hm =>
      simp only [Bool.and_eq_true,beq_iff_eq] at hs
      by_cases hex : ∃ c ∈ S, c.2 = m
      · obtain ⟨c,hc,rfl⟩ := hex
        have he := ha.erase hc rfl
        have hu := hf.erase hc hs.1.1 hs.1.2
        have hcard := card_erase_of_mem hc
        have hpos := card_pos.mpr (show S.Nonempty from ⟨c,hc⟩)
        rcases Nat.eq_zero_or_pos (f (c.1%w)) with hz|ht
        · have hf' : charge f (c.1%w) v = f := by
            funext j
            by_cases hj : j = c.1%w <;> simp [charge,hj,hz]
          rw [hf'] at hu
          obtain ⟨C,hC,hk,hg⟩ := ih hw (hv.mono (erase_subset c S)) he hs.2 hu hA
          exact ⟨C,Plan.skip hm hC,by omega,by intro h; omega⟩
        obtain ⟨ht,hp⟩ := rows_debit hA (Nat.mod_lt c.1 hw) ht v
        obtain ⟨C,hC,hk,hg⟩ := ih hw (hv.mono (erase_subset c S)) he hs.2 hu hp
        refine ⟨c.2::C,Plan.use hm ht hC,by simp;omega,?_⟩
        intro hl t hts
        by_cases htc : t=c
        · simp [htc]
        · exact List.mem_cons_of_mem _ (hg (by rw [List.length_cons] at hl; omega)
            t (mem_erase.mpr ⟨htc,hts⟩))
      · push Not at hex
        obtain ⟨C,hC,hk,hg⟩ := ih hw hv (ha.skip hex) hs.2 hf hA
        exact ⟨C,Plan.skip hm hC,hk,hg⟩


theorem checked_system {G : List ℕ} {k : ℕ} (hu : 0 < U) (hv : Valid S) (hc : Covers S)
    (hd : ∀ c ∈ S, c.2 ∣ D*U) (ha : Available S es) (hs : schedule D U 1 es)
    (ht : check G es [U] k true) (hb : S.card ≤ k) :
    S.card = k ∧ ∀ c ∈ S, c.2 ∈ G := by
  have he : ([U] : Rows).Perm (rows 1 (fun _ => U)) := by simp [rows,hu]
  obtain ⟨C,hC,hk,hg⟩ := schedule_complete one_pos hv ha hs
    (f := fun _ => U) (fun x => slice_mass hv hc hd x) he
  obtain ⟨h₁,_,h₂⟩ := hC.checked ht (hk.trans hb)
  exact ⟨by omega,fun c hcs => h₂ _ (hg (by omega) c hcs)⟩

def allDivisors (M lower : ℕ) (es : List Event) : Bool :=
  (List.range (M+1)).all fun m =>
    decide (m < lower) || !decide (m ∣ M) || (es.map Prod.fst).contains m

theorem divisor_mem {M lower : ℕ} (hp : 0 < M) (h : allDivisors M lower es)
    (hl : lower ≤ m) (hd : m ∣ M) : m ∈ es.map Prod.fst := by
  have hu := List.all_eq_true.mp h m (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hp hd)))
  simpa [not_lt_of_ge hl,hd] using hu

theorem distinct_available {M lower : ℕ} (hp : 0 < M) (ha : allDivisors M lower es)
    (hd : ∀ c ∈ S, c.2 ∣ M) (hl : ∀ c ∈ S, lower ≤ c.2) (hs : Distinct S) : Available S es := by
  intro m
  rcases (S.filter fun c => c.2=m).eq_empty_or_nonempty with he|hn
  · simp [he]
  obtain ⟨c,hc⟩ := hn
  obtain ⟨hc',rfl⟩ := mem_filter.mp hc
  refine le_trans (b := 1) ?_ (List.count_pos_iff.mpr (divisor_mem hp ha (hl c hc') (hd c hc')))
  exact card_le_one.mpr fun x hx y hy => hs (mem_filter.mp hx).1 (mem_filter.mp hy).1
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

end Early.Cover
