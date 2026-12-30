import FunctionFieldSarkozy.FullProduct

/-! Put the full product and the truncated product on the same set of frequencies. -/
namespace FunctionFieldSarkozy.Paper.Tail
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {R X : ℕ}

def allowed (K : Type*) [Field K] [Fintype K] (R X : ℕ) :=
  (univ.filter (fun v : LocalTuple K R => (modulus v).natDegree ≤ X)).image combined

theorem mem_allowed (hx : X ≤ R) {χ : AddChar K[X] ℂ} :
    χ ∈ allowed K R X ↔ Conductor X χ := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    have he := denom_eq (denominator_combined v)
    exact ⟨by rw [he]; exact modulus_monic v,by rw [he]; exact
      (primorial_squarefree K R).squarefree_of_dvd (modulus_dvd_primorial v),
      by rw [he]; exact (mem_filter.mp hv).2⟩
  · intro h
    obtain ⟨v,rfl⟩ := has_tuple h.denominator h.sq (h.degree.trans hx)
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,by
      rw [← denom_eq (denominator_combined v)]; exact h.degree⟩,rfl⟩

theorem extend_sum (hx : X ≤ R) (F : AddChar K[X] ℂ → ℂ) :
    ∑ v : LocalTuple K X, (if (modulus v).natDegree ≤ X then F (combined v) else 0) =
      ∑ v : LocalTuple K R, if (modulus v).natDegree ≤ X then F (combined v) else 0 := by
  have he : allowed K X X = allowed K R X :=
    Finset.ext fun _ => (mem_allowed le_rfl).trans (mem_allowed hx).symm
  have hh := congrArg (fun S => ∑ χ ∈ S, F χ) he
  simpa only [allowed,sum_image combined_injective.injOn,sum_filter] using hh

def cut (b : ℝ → ℝ) (X : ℕ) (v : LocalTuple K R) :=
  if (modulus v).natDegree ≤ X then ram b (modulus v) else 0

theorem truncated_lift (hx : X ≤ R) (b : ℝ → ℝ) (f : K[X]) :
    (truncated b X f:ℂ) = ∑ v : LocalTuple K R, (cut b X v:ℂ) * combined v f := by
  have h := extend_sum hx (fun χ : AddChar K[X] ℂ => (ram b (denom χ):ℂ)*χ f)
  simp only [denom_eq (denominator_combined _)] at h
  rw [truncated_expansion]
  apply Eq.trans _ (h.trans ?_)
  · refine sum_congr rfl ?_
    intro v _
    split
    next hd => rw [alpha_product b v hd,ram]
    next hd => simp [alpha,hd]
  · refine sum_congr rfl ?_
    intro v _
    unfold cut
    split <;> simp

abbrev Rows (K : Type*) [Field K] [Fintype K] (R : ℕ) := Triple K R R

def mods (v : Rows K R) : Three K := (modulus v.1,modulus v.2.1,modulus v.2.2)
def twists (v : Rows K R) := combined v.1 1 * combined v.2.1 (-1)
def inside (N : ℕ) (p : Three K) : Prop :=
  p.1.natDegree ≤ N/4 ∧ p.2.1.natDegree ≤ N/12 ∧ p.2.2.natDegree ≤ N/12
def amp (p : Three K) : ℂ :=
  ↑(ram aLambda p.1) * ↑(ram aLambda p.2.1) * ↑(ram aH p.2.2)
def row (v : Rows K R) := amp (mods v) * twists v

theorem full_rows (R : ℕ) (f : K[X]) :
    (full R f:ℂ) = ∑ v : Rows K R, row v * freq v f := by
  rw [full_product]
  unfold unrestricted
  rw [Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  simp only [row,amp,mods,twists,freq,AddChar.mul_apply,sub_eq_add_neg,AddChar.map_add_eq_mul]
  ring

theorem proxy_rows (N : ℕ) (f : K[X]) :
    (proxy N f:ℂ) = ∑ v : Rows K (N/4), (if inside N (mods v) then row v else 0) * freq v f := by
  have h : N/12 ≤ N/4 := by omega
  rw [proxy,Complex.ofReal_mul,Complex.ofReal_mul,truncated_lift (show N/4 ≤ N/4 from le_rfl),
    truncated_lift h,truncated_lift h,Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  simp only [row,amp,mods,twists,freq,inside,AddChar.mul_apply,sub_eq_add_neg,AddChar.map_add_eq_mul]
  unfold cut
  by_cases ha : (modulus a).natDegree ≤ N/4 <;>
    by_cases hb : (modulus b).natDegree ≤ N/12 <;>
    by_cases hc : (modulus c).natDegree ≤ N/12 <;> simp [ha,hb,hc]
  ring

end
end FunctionFieldSarkozy.Paper.Tail
