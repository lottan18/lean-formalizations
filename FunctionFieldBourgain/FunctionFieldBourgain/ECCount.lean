import FunctionFieldBourgain.ECSquare

/-! # Refining systems of congruences to a common modulus
The two partitions in Kuo–Liu–Zhao Lemma 4.3 use this counting lemma. -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Finset Polynomial
open scoped Classical
variable {I J F : Type*} [Fintype I] [Fintype J] [Field F] [Fintype F]
    {w : F[X]} {l : ℕ}

omit [Fintype F] [Fintype I] [Fintype J] in
theorem congruence_labels (w : F[X]) (m : I → ℕ) (hm : ∀ i, m i ≤ l)
    (Y : J → I → F[X]) (hY : ∀ b c i, w^(m i) ∣ Y b i - Y c i) :
    ∃ f : J → (i : I) → AdjoinRoot (w^(l-m i)),
      ∀ b c, f b = f c → ∀ i, w^l ∣ Y b i - Y c i := by
  cases isEmpty_or_nonempty J with
  | inl h => exact ⟨fun _ _ => 0,fun b => (h.false b).elim⟩
  | inr h =>
    obtain ⟨a⟩ := h
    choose z hz using fun b i => hY b a i
    refine ⟨fun b i => AdjoinRoot.mk _ (z b i),?_⟩
    intro b c he i
    have hd : w^(l-m i) ∣ z b i - z c i := AdjoinRoot.mk_eq_mk.mp (congrFun he i)
    rw [← sub_sub_sub_cancel_right (Y b i) (Y c i) (Y a i),hz,hz,← mul_sub]
    simpa only [← pow_add,Nat.add_sub_of_le (hm i)] using
      mul_dvd_mul_left (w^(m i)) hd

theorem refine_system (hw : w ≠ 0) (m : I → ℕ) (hm : ∀ i, m i ≤ l)
    (Y : J → I → F[X]) (hY : ∀ b c i, w^(m i) ∣ Y b i - Y c i)
    {B : ℕ} (hb : ∀ S : Finset J, (∀ b ∈ S, ∀ c ∈ S, ∀ i, w^l ∣ Y b i - Y c i) →
      S.card ≤ B) :
    Fintype.card J ≤ B * ((Fintype.card F)^w.natDegree)^(∑ i, (l-m i)) := by
  obtain ⟨f,hf⟩ := congruence_labels w m hm Y hY
  let E (i) := AdjoinRoot (w^(l-m i))
  let b (i) := (AdjoinRoot.powerBasis (pow_ne_zero (l-m i) hw)).basis
  let : ∀ i, Fintype (E i) := fun i => Module.fintypeOfFintype (b i)
  have he (i) : Fintype.card (E i) = (Fintype.card F ^ w.natDegree)^(l-m i) := by
    rw [Module.card_eq_pow_finrank (K:=F),Module.finrank_eq_card_basis (b i),Fintype.card_fin,
      AdjoinRoot.powerBasis_dim,natDegree_pow,← pow_mul,mul_comm w.natDegree]
  have hh : Set.MapsTo f (↑(univ : Finset J)) ↑(univ : Finset (∀ i, E i)) :=
    fun _ _ => mem_univ _
  rw [← card_univ,card_eq_sum_card_fiberwise hh]
  apply (sum_le_sum (g:=fun _ => B) (fun t _ =>
    hb _ (fun x hx y hy => hf x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)))).trans_eq
  rw [sum_const,card_univ,smul_eq_mul,Fintype.card_pi,mul_comm]
  apply congrArg (B * ·)
  exact (prod_congr rfl (fun i _ => he i)).trans (prod_pow_eq_pow_sum _ _ _)

end FunctionFieldBourgain.EC
