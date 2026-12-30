import FunctionFieldBourgain.LLWDirichlet

/-! # Lê–Liu–Wooley, Lemma 3.3
For (k,g)-sets distinct monics have separated frequencies. The first
factor in the difference of powers has degree (k−1)M since p ∤ k. -/

noncomputable section
namespace FunctionFieldBourgain.LLWProof
open Polynomial Finset
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [CharP F p]
  {g u v : F[X]} {M N k : ℕ}

/-- Definition 2.3. -/
def KG (k : ℕ) (g : F[X]) (L : Finset F[X]) :=
  ∀ u ∈ L, ∀ v ∈ L, g ∣ u^k - v^k ↔ g ∣ u - v

omit [Fintype F] in
theorem degree_pow_diff (hk : ¬p ∣ k)
    (hu : u.Monic) (hv : v.Monic) (hu' : u.natDegree = M) (hv' : v.natDegree = M)
    (hne : u ≠ v) :
    u^k - v^k ≠ 0 ∧ (u^k - v^k).natDegree = (k-1)*M + (u-v).natDegree := by
  let f (i : ℕ) := u ^ i * v ^ (k-1-i)
  let b := (k-1)*M
  have hd (i) (hi : i ∈ range k) : (f i).natDegree = b := by
    rw [mem_range] at hi
    dsimp [f,b]
    rw [natDegree_mul (hu.pow _).ne_zero (hv.pow _).ne_zero,
      natDegree_pow,natDegree_pow,hu',hv',← add_mul,show i+(k-1-i)=k-1 by omega]
  have hc : (∑ i ∈ range k, f i).coeff b ≠ 0 := by
    rw [finsetSum_coeff,sum_eq_card_nsmul (b:=(1:F)) (fun i hi => by
      rw [← hd i hi]
      exact ((hu.pow _).mul (hv.pow _)).coeff_natDegree),card_range,nsmul_eq_mul,mul_one]
    exact (CharP.cast_eq_zero_iff F p k).not.mpr hk
  have hz : (∑ i ∈ range k, f i) ≠ 0 := fun h => hc (by simp [h])
  have he := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_sum_le_of_forall_le _ _ (fun i hi => (hd i hi).le)) hc
  rw [← geom_sum₂_mul]
  exact ⟨mul_ne_zero hz (sub_ne_zero.mpr hne), by rw [natDegree_mul hz (sub_ne_zero.mpr hne),he]⟩

omit [CharP F p] in
/-- Estimate (3.2), expressed contrapositively. -/
theorem close_implies_dvd {α : Torus F} {a b : ℕ}
    (hg : Reduced g (roundFrac α g)) (ha : Close a (multiplyFreq α g))
    (hd : g.natDegree ≤ b) (hu : u.natDegree ≤ a)
    (h : Close b (multiplyFreq α u)) : g ∣ u := by
  let β := roundFrac α g
  have hβ := close_residue hg.1 ha
  have he : multiplyFreq β u = 0 := by
    apply kills_of_close hg.1
    · intro x hx
      exact hg.2.1 (u*x) (dvd_mul_of_dvd_right hx _)
    · intro x _ hxd
      have hsmall := h _ (mem_ball.mpr (degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (hxd.trans_le hd))))
      have hbig : (u*x).natDegree < a + g.natDegree :=
        natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt hu hxd)
      have hc := hβ (u*x) (mem_ball.mpr (degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr hbig)))
      exact (sub_eq_zero.mp hc).symm.trans hsmall
  apply hg.2.2
  rintro _ ⟨x,rfl⟩
  exact LinearMap.congr_fun he x

theorem close_pair (hk : ¬p ∣ k) {α : Torus F}
    (hg : Reduced g (roundFrac α g)) (ha : Close (k*M) (multiplyFreq α g))
    (hd : g.natDegree ≤ k*(N-M))
    (hu : u.Monic) (hv : v.Monic) (hu' : u.natDegree = M) (hv' : v.natDegree = M)
    (hne : u ≠ v) (hkg : g ∣ u^k - v^k → g ∣ u-v)
    (h : Close (k*(N-M)) (multiplyFreq α (u^k) - multiplyFreq α (v^k))) :
    g.natDegree ≤ M ∧ Close (k*N-M) (multiplyFreq α g) := by
  have hp : 0 < k := Nat.pos_of_ne_zero (fun e => hk (e.symm ▸ dvd_zero p))
  have hh : Close (k*(N-M)) (multiplyFreq α (u^k-v^k)) := by
    intro x hx
    simpa only [multiplyFreq_apply,sub_mul,map_sub,LinearMap.sub_apply] using h x hx
  have hdeg : (u^k-v^k).natDegree ≤ k*M := (natDegree_sub_le _ _).trans
    (by rw [natDegree_pow,natDegree_pow,hu',hv',max_self])
  have hpow := close_implies_dvd hg ha hd hdeg hh
  have huvd := natDegree_le_of_dvd (hkg hpow) (sub_ne_zero.mpr hne)
  have huv : (u-v).natDegree ≤ M := (natDegree_sub_le _ _).trans (by rw [hu',hv',max_self])
  refine ⟨huvd.trans huv,?_⟩
  obtain ⟨hnz,he⟩ := degree_pow_diff hk hu hv hu' hv' hne
  obtain ⟨w,hw⟩ := hpow
  have hw₀ : w ≠ 0 := by intro e; exact hnz (by simp [hw,e])
  rw [hw,natDegree_mul hg.1.ne_zero hw₀] at he hdeg
  rw [hw] at hh
  have hshift : Close (k*(N-M)) (multiplyFreq (multiplyFreq α g) w) := by
    intro x hx
    simpa only [multiplyFreq_apply,mul_assoc] using hh x hx
  apply (close_extend hw₀ ha (by omega) hshift).mono
  have heq : (k-1)*M + M = k*M := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,
    Nat.sub_add_cancel hp]
  rw [Nat.mul_sub]
  omega

/-- Lemma 3.3 at the scale k(N−M) needed in (3.9). -/
theorem spacing (hk : ¬p ∣ k) {α : Torus F} {L : Finset F[X]}
    (hg : Reduced g (roundFrac α g)) (ha : Close (k*M) (multiplyFreq α g))
    (hd : g.natDegree ≤ k*(N-M))
    (hl : ∀ u ∈ L, Monic u ∧ u.natDegree = M)
    (hkg : KG k g L) (hbad : ¬(g.natDegree ≤ M ∧ Close (k*N-M) (multiplyFreq α g))) :
    ∀ u ∈ L, ∀ v ∈ L, u ≠ v →
      ¬Close (k*(N-M)) (multiplyFreq α (u^k) - multiplyFreq α (v^k)) := by
  intro u hu v hv hne h
  exact hbad (close_pair hk hg ha hd (hl u hu).1 (hl v hv).1 (hl u hu).2 (hl v hv).2 hne
    (hkg u hu v hv).mp h)

end FunctionFieldBourgain.LLWProof
