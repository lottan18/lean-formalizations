import OddPowers.VMVTJetsDigit

/-! Splitting a Taylor expansion after the prescribed coefficients.
We keep a multiple of the modulus and an integral polynomial
times the first untreated power of X. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace OddPowers.VMVT
namespace Jets

variable {p N l m a b j : ℕ} {D u v : ℤ} {P W : Polynomial ℤ}

lemma split_low (h : ∀ i ≤ l, D ∣ P.coeff i) :
    ∃ T H : Polynomial ℤ, P=C D*T+X^(l+1)*H := by
  let T : Polynomial ℤ := ∑ i ∈ range (l+1), C (P.coeff i / D) * X^i
  have ht (i : ℕ) (hi : i<l+1) : T.coeff i=P.coeff i / D := by
    rw [show T = ∑ j ∈ range (l+1), C (P.coeff j / D) * X^j from rfl,
      finsetSum_coeff,Finset.sum_eq_single i]
    · rw [coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one]
    · intro j _ hji
      rw [coeff_C_mul,coeff_X_pow,if_neg hji.symm,mul_zero]
    · exact fun hn => (hn (mem_range.mpr hi)).elim
  have hd : X^(l+1) ∣ P-C D*T := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,coeff_C_mul,ht i hi,Int.mul_ediv_cancel' (h i (by omega)),sub_self]
  obtain ⟨H,hH⟩ := hd
  exact ⟨T,H,by rw [←hH,add_sub_cancel]⟩

lemma expansion (h₀ : W.coeff 0=0) (ht : Matches D u l P W.coeff) :
    ∃ T H : Polynomial ℤ, ∀ z : ℤ, P.eval (u+z)-P.eval u =
      W.eval z+D*T.eval z+z^(l+1)*H.eval z := by
  have h : ∀ i ≤ l, D ∣ (taylor u P-C (P.eval u)-W).coeff i := by
    intro i hi
    rw [coeff_sub,coeff_sub,coeff_C]
    by_cases he : i=0
    · rw [he,taylor_coeff_zero,if_pos rfl,h₀,sub_self,sub_self]
      exact dvd_zero _
    · rw [if_neg he,sub_zero]
      exact (dvd_sub_comm.mp (ht i (mem_Icc.mpr ⟨by omega,hi⟩)))
  obtain ⟨T,H,hH⟩ := split_low h
  refine ⟨T,H,?_⟩
  intro z
  have he := congrArg (Polynomial.eval z) hH
  rw [eval_sub,eval_sub,taylor_eval,eval_C,eval_add,eval_mul,eval_C,eval_mul,
    eval_pow,eval_X,add_comm z u] at he
  rw [sub_eq_iff_eq_add.mp he]
  ring

lemma vanish (ht : Matches ((p:ℤ)^((m+1)*b)) v m P (fun _ => 0)) (z : ℤ) :
    Int.ModEq ((p:ℤ)^((m+1)*b)) (P.eval (v+(p:ℤ)^b*z)-P.eval v) 0 := by
  have ht' : Matches ((p:ℤ)^((m+1)*b)) v m P (0:Polynomial ℤ).coeff := by
    simpa [Matches] using ht
  obtain ⟨T,H,he⟩ := expansion (coeff_zero _) ht'
  apply Int.modEq_zero_iff_dvd.mpr
  rw [he,eval_zero,zero_add,mul_pow,←pow_mul,mul_comm b (m+1)]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

def scaled (p a l j : ℕ) (H : Polynomial ℤ) :=
  X^j+C ((p:ℤ)^(a*(l+1-j))) * X^(l+1) * H.comp (C ((p:ℤ)^a)*X)

lemma scaled_standard (ha : 0<a) (hj : j≤l) (H : Polynomial ℤ) :
    Polynomial.map (Int.castRingHom (ZMod p)) (scaled p a l j H) = X^j := by
  have h₀ : Int.castRingHom (ZMod p) (p:ℤ) = 0 := by
    change ((p:ℤ):ZMod p)=0
    rw [Int.cast_natCast,ZMod.natCast_eq_zero_iff]
  have hp : 0 < a*(l+1-j) := Nat.mul_pos ha (by omega)
  rw [scaled,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,map_pow,h₀,
    zero_pow hp.ne',C_0,zero_mul,zero_mul,add_zero]

lemma scaled_eval (p a : ℕ) (hj : j≤l) (H : Polynomial ℤ) (z : ℤ) :
    (p:ℤ)^(j*a) * (scaled p a l j H).eval z =
      ((p:ℤ)^a*z)^j + ((p:ℤ)^a*z)^(l+1) * H.eval ((p:ℤ)^a*z) := by
  have he : j*a+a*(l+1-j)=a*(l+1) := by
    rw [mul_comm j,←mul_add,Nat.add_sub_of_le (show j≤l+1 by omega)]
  rw [scaled,eval_add,eval_pow,eval_X,eval_mul,eval_mul,eval_C,eval_pow,eval_X,
    eval_comp,eval_mul,eval_C,eval_X,mul_add]
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←mul_assoc,←mul_assoc,←pow_add,he,mul_comm j a]

lemma first_center (ha : 0<a) (hj : j ∈ Icc 1 l)
    (ht : Matches ((p:ℤ)^N) u l P ((X:Polynomial ℤ)^j).coeff) :
    ∃ G : Polynomial ℤ, Polynomial.map (Int.castRingHom (ZMod p)) G=X^j ∧
      ∀ z : ℤ, Int.ModEq ((p:ℤ)^N) (P.eval (u+(p:ℤ)^a*z)-P.eval u)
        ((p:ℤ)^(j*a) * G.eval z) := by
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  obtain ⟨T,H,he⟩ := expansion (W:=X^j) (by rw [coeff_X_pow,if_neg (by omega)]) ht
  refine ⟨scaled p a l j H,scaled_standard ha hj₂ H,?_⟩
  intro z
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-T.eval ((p:ℤ)^a*z),?_⟩
  rw [scaled_eval p a hj₂,he,eval_pow,eval_X]
  ring

end Jets

end OddPowers.VMVT
end
