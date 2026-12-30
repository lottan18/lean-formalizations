import GroupIntersective.Complete

/-! Section 6 sieve sets, residue invariance and the zero case
of Proposition 7.2. -/
noncomputable section
open Polynomial Finset
namespace GroupIntersective

def W (f : ℤ[X]) (U : ℝ) (n : ℤ) : Prop :=
  ∀ p ∈ smallPrimes U, ¬ ((p^gamma f p : ℕ):ℤ) ∣ (derivative f).eval n

def Wq (f : ℤ[X]) (U : ℝ) (q : ℕ) (b : ℤ) : Prop :=
  ∀ p ∈ smallPrimes U, p^gamma f p ∣ q → ¬ ((p^gamma f p : ℕ):ℤ) ∣ (derivative f).eval b

def rootsMod (g : ℤ[X]) (M : ℕ) [NeZero M] :=
  (univ : Finset (ZMod M)).filter (fun t => (g.map (Int.castRingHom (ZMod M))).eval t = 0)

def j (f : ℤ[X]) (p : ℕ) : ℕ :=
  if h : p ≠ 0 then
    let : NeZero p := ⟨h⟩
    (rootsMod (derivative f) (p ^ gamma f p)).card
  else 0

theorem cast_eval_iff (g : ℤ[X]) (M : ℕ) (n : ℤ) :
    (g.map (Int.castRingHom (ZMod M))).eval (n:ZMod M) = 0 ↔ (M:ℤ) ∣ g.eval n := by
  rw [eval_map,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact iff_of_eq (congrArg (fun t => t = 0) (eval₂_at_apply (p:=g) (Int.castRingHom (ZMod M)) n))

theorem dvd_eval_congr (g : ℤ[X]) {M q : ℕ} (hM : M ∣ q) {a b : ℤ}
    (hab : a ≡ b [ZMOD (q:ℤ)]) : (M:ℤ) ∣ g.eval a ↔ (M:ℤ) ∣ g.eval b := by
  rw [← cast_eval_iff,← cast_eval_iff,
    (ZMod.intCast_eq_intCast_iff a b M).mpr (hab.of_dvd (Int.natCast_dvd_natCast.mpr hM))]

variable {f : ℤ[X]} {U : ℝ} {q p : ℕ}

theorem Wq_congr {a b : ℤ} (hab : a ≡ b [ZMOD (q:ℤ)]) :
    Wq f U q a ↔ Wq f U q b := by
  exact ⟨fun h r hr hd => mt (dvd_eval_congr (derivative f) hd hab).mpr (h r hr hd),
    fun h r hr hd => mt (dvd_eval_congr (derivative f) hd hab).mp (h r hr hd)⟩

theorem W_to_Wq {n : ℤ} (hn : W f U n) : Wq f U q n :=
  fun r hr _ => hn r hr

open Classical in
theorem proposition_7_2_zero {b : ℤ} (hb : ¬Wq f U q b) (s : Finset ℤ)
    {R : Type*} [AddCommMonoid R] (g : ℤ → R) :
    ∑ n ∈ s with W f U n ∧ n ≡ b [ZMOD (q:ℤ)], g n = 0 := by
  classical
  apply sum_eq_zero
  intro n hn
  obtain ⟨hw,hc⟩ := (mem_filter.mp hn).2
  exact False.elim (hb ((Wq_congr hc).mp (W_to_Wq hw)))

theorem j_eq (f : ℤ[X]) (hp : p.Prime) [NeZero p] :
    j f p = (rootsMod (derivative f) (p ^ gamma f p)).card := by
  rw [j,dif_pos hp.ne_zero]

theorem j_lt (hd : 2 ≤ f.natDegree) (hp : p.Prime) : j f p < p ^ gamma f p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hn := gamma_spec hd hp
  unfold zeroMod at hn
  obtain ⟨n,hne⟩ := not_forall.mp hn
  rw [j_eq f hp]
  let M := p ^ gamma f p
  have hs : rootsMod (derivative f) M ⊂ univ :=
    filter_ssubset.mpr ⟨(n:ZMod M),mem_univ _,mt (cast_eval_iff _ _ _).mp hne⟩
  simpa only [card_univ,ZMod.card] using card_lt_card hs

theorem j_prime (hd : 2 ≤ f.natDegree) (hp : p.Prime) (hg : gamma f p = 1) :
    j f p ≤ min (f.natDegree-1) (p-1) := by
  let : Fact p.Prime := ⟨hp⟩
  have hn := gamma_spec hd hp
  rw [hg,pow_one,zeroMod] at hn
  obtain ⟨n,hne⟩ := not_forall.mp hn
  have hlt := j_lt hd hp
  rw [hg,pow_one] at hlt
  refine le_min ?_ (by omega)
  have he : p ^ gamma f p = p := by rw [hg,pow_one]
  have he' := congrArg (fun M => if hM : M ≠ 0 then
    let : NeZero M := ⟨hM⟩
    (rootsMod (derivative f) M).card else 0) he
  dsimp only at he'
  rw [dif_pos (pow_ne_zero _ hp.ne_zero),dif_pos hp.ne_zero] at he'
  rw [j_eq f hp,he']
  let g := (derivative f).map (Int.castRingHom (ZMod p))
  have hgn : g ≠ 0 := by
    intro he
    exact hne ((cast_eval_iff _ _ _).mp (by change g.eval _ = 0; rw [he,eval_zero]))
  have hs : rootsMod (derivative f) p ⊆ g.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hgn).mpr (mem_filter.mp hx).2)
  apply (card_le_card hs).trans
  apply g.roots.toFinset_card_le.trans
  rw [← natDegree_derivative]
  exact (card_roots' g).trans natDegree_map_le

def localFactor (f : ℤ[X]) (p : ℕ) : ℝ :=
  1 - (j f p:ℝ) / ((p:ℝ)^gamma f p)

theorem localFactor_pos (hd : 2 ≤ f.natDegree) (hp : p.Prime) : 0 < localFactor f p := by
  have ht := hp.pos
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast j_lt hd hp))

theorem localFactor_le_one (f : ℤ[X]) (p : ℕ) : localFactor f p ≤ 1 :=
  sub_le_self _ (by positivity)

end GroupIntersective
