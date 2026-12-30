import Early.CoverOrbit

/-! Iterating the doubling construction at the end of §2.
Definition 2.8 tests both S and S+1, so the assertion about
primitive generators is made on affine equivalence classes.
We verify that doubling respects and reflects affine equivalence,
and that the primitive class at the base of a tower is unique. -/
open Finset Function
namespace Early.Cover

variable {k l i j : ℕ} {S T : System} {a b n : ℤ}

theorem delta_injective : Injective delta := by
  intro S T h
  have he := congrArg (fun U : System => U.erase (1,2)) h
  simp only [delta,erase_insert (odd_not_mem _)] at he
  exact Finset.image_injective twice_injective he

theorem period_dvd_delta (S : System) : period S ∣ period (delta S) := by
  apply Finset.lcm_dvd
  intro c hc
  have ht : twice c ∈ delta S := mem_insert_of_mem (mem_image_of_mem _ hc)
  exact (dvd_mul_left c.2 2).trans (divides_period ht)

theorem delta_period_dvd (S : System) : period (delta S) ∣ 2*period S := by
  apply Finset.lcm_dvd
  intro c hc
  rcases mem_insert.mp hc with rfl|hc
  · exact dvd_mul_right _ _
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
  exact Nat.mul_dvd_mul_left _ (divides_period hd)

theorem delta_unit (h : b*a ≡ 1 [ZMOD (period (delta S):ℤ)]) :
    a % 2 = 1 ∧ a.natAbs.Coprime (period S) := by
  have hd : 2 ∣ period (delta S) := divides_period (show (1,2) ∈ delta S from mem_insert_self ..)
  have hp : b*a ≡ 1 [ZMOD 2] := h.of_dvd (by exact_mod_cast hd)
  have hu := (inverse_iff _ _).mp ⟨b,h⟩
  refine ⟨?_,hu.of_dvd_right (period_dvd_delta S)⟩
  unfold Int.ModEq at hp
  rw [Int.mul_emod] at hp
  by_contra hn
  rw [show a%2=0 by omega] at hp
  norm_num at hp

theorem odd_lift (ha : b*a ≡ 1 [ZMOD (period S:ℤ)]) :
    ∃ u : ℤ, u ≡ a [ZMOD (period S:ℤ)] ∧ u%2 = 1 ∧
      u.natAbs.Coprime (period (delta S)) := by
  let m := (period S:ℤ)
  let u := if a%2=1 then a else a+m
  have he : u ≡ a [ZMOD (period S:ℤ)] := by
    unfold u m
    split <;> simp [Int.ModEq]
  have ho : u%2 = 1 := by
    unfold u
    split
    · assumption
    · by_contra hn
      have hd : (2:ℤ) ∣ (period S:ℤ) := by unfold m at hn; omega
      have hp : b*a ≡ 1 [ZMOD 2] := ha.of_dvd hd
      unfold Int.ModEq at hp
      rw [Int.mul_emod,show a%2=0 by omega] at hp
      norm_num at hp
  have hp : u.natAbs.Coprime 2 := (inverse_iff _ _).mp ⟨1,by simpa [Int.ModEq] using ho⟩
  have hu := (inverse_iff _ _).mp ⟨b,(he.mul_left b).trans ha⟩
  exact ⟨u,he,ho,(hp.mul_right hu).of_dvd_right (delta_period_dvd S)⟩

theorem affine_delta (hv : Valid S) (ho : a%2=1) (n : ℤ) :
    affine a (2*n) (delta S) = delta (affine a n S) := by
  have hodd : act a (2*n) (1,2) = (1,2) :=
    (act_iff (c := (1,2)) (r := 1) (m := 2) (by decide) (by decide)).mpr ⟨rfl,by simp [Int.ModEq,Int.add_emod,ho]⟩
  rw [affine,delta,image_insert,hodd,delta,affine,image_image,image_image]
  congr 1
  refine image_congr fun c hc => ?_
  have hm : (c.2:ℤ) ≠ 0 := by have := hv c hc; omega
  refine Prod.ext ?_ rfl
  simp only [Function.comp_apply,twice,act,Nat.cast_mul,Nat.cast_ofNat]
  rw [show a * (2 * (c.1:ℤ)) + 2*n = 2 * (a*c.1+n) by ring,
    Int.mul_emod_mul_of_pos _ _ (by decide : (0:ℤ) < 2),
    Int.toNat_mul (by decide) (Int.emod_nonneg _ hm)]
  rfl

theorem Equivalent.delta_map (h : Equivalent S T) (hs : Valid S) :
    Equivalent (delta S) (delta T) := by
  obtain ⟨a,b,n,ha,rfl⟩ := h
  obtain ⟨u,hu,ho,hc⟩ := odd_lift ha
  obtain ⟨v,hv⟩ := (inverse_iff _ _).mpr hc
  refine ⟨u,v,2*n,hv,?_⟩
  rw [affine_delta hs ho]
  apply congrArg delta
  refine image_congr fun c hh => ?_
  refine Prod.ext ?_ rfl
  apply Int.ofNat_injective
  have hp : 0 < c.2 := by have := hs c hh; omega
  change ((act u n c).1:ℤ) = ((act a n c).1:ℤ)
  rw [act_residue _ _ hp,act_residue _ _ hp]
  exact ((hu.of_dvd (Nat.cast_dvd_cast (divides_period hh))).mul_right (c.1:ℤ)).add_right n

theorem Equivalent.delta_cancel (h : Equivalent (delta S) (delta T))
    (hs : Valid S) (ht : Valid T) (hd : Distinct T) : Equivalent S T := by
  obtain ⟨a,b,n,ha,he⟩ := h
  obtain ⟨ho,hc⟩ := delta_unit ha
  have h₁ := show (1,2) ∈ delta S from mem_insert_self ..
  have h₂ := show (1,2) ∈ delta T from mem_insert_self ..
  have hh : act a n (1,2) ∈ delta T := he ▸ mem_image_of_mem _ h₁
  have hg := (delta_distinct ht).mpr hd hh h₂ rfl
  have hu := ((act_iff (c := (1,2)) (r := 1) (m := 2) (by decide) (by decide)).mp hg).2
  simp only [Int.ModEq,Nat.cast_ofNat,Nat.cast_one,mul_one] at hu
  have hn : (2:ℤ) ∣ n := by omega
  obtain ⟨t,rfl⟩ := hn
  rw [affine_delta hs ho] at he
  obtain ⟨d,hd⟩ := (inverse_iff _ _).mpr hc
  exact ⟨a,d,t,hd,delta_injective he⟩

theorem Primitive.no_parent (h : Primitive (k+1) S) (hS : Valid S)
    (ht : Member k T) : ¬ Equivalent S (delta T) := by
  intro he
  obtain ⟨a,b,n,ha,hg⟩ := Equivalent.symm hS he
  obtain ⟨ho,hc⟩ := delta_unit ha
  have hq (j : ℤ) : Member k (affine a j T) := ht.affine hc j
  by_cases hn : (2:ℤ) ∣ n
  · obtain ⟨j,rfl⟩ := hn
    rw [affine_delta ht.1 ho] at hg
    exact (h _ (hq j)).1 hg.symm
  · have hn' : (2:ℤ) ∣ n+1 := by omega
    obtain ⟨j,hj⟩ := hn'
    apply (h _ (hq j)).2
    rw [←hg,affine_comp (delta_valid ht.1),one_mul,one_mul,hj,affine_delta ht.1 ho]

theorem Member.iterate_delta (h : Member k S) (i : ℕ) : Member (k+i) (delta^[i] S) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [iterate_succ_apply',←Nat.add_assoc]
    exact (proposition_2_9 ih.1).mpr ih

theorem primitive_base (h : Member k S) :
    ∃ l i T, l+i=k ∧ Member l T ∧ Primitive l T ∧ Equivalent S (delta^[i] T) := by
  induction k generalizing S with
  | zero => exact (proposition_2_5 (by decide) h).elim
  | succ k ih =>
    by_cases hp : Primitive (k+1) S
    · exact ⟨k+1,0,S,rfl,h,hp,Equivalent.refl h.1⟩
    have hparent : ∃ U, Member k U ∧ (S = delta U ∨ affine 1 1 S = delta U) := by
      by_contra he
      apply hp
      exact fun U hU => ⟨fun h => he ⟨U,hU,Or.inl h⟩,fun h => he ⟨U,hU,Or.inr h⟩⟩
    obtain ⟨U,hu,he⟩ := hparent
    have hs : Equivalent S (delta U) := by
      rcases he with he|he
      · exact he ▸ Equivalent.refl h.1
      · exact ⟨1,1,1,by simp,he⟩
    obtain ⟨l,i,T,hk,ht,hp,he⟩ := ih hu
    refine ⟨l,i+1,T,by omega,ht,hp,?_⟩
    rw [iterate_succ_apply']
    exact Equivalent.trans h.1 hs (he.delta_map hu.1)

theorem primitive_base_unique (hs : Member k S) (ht : Member l T)
    (hp : Primitive k S) (hq : Primitive l T)
    (he : Equivalent (delta^[i] S) (delta^[j] T)) :
    i = j ∧ k = l ∧ Equivalent S T := by
  have hsize : k+i = l+j := by
    obtain ⟨a,b,n,_,ha⟩ := he
    have hc := (hs.iterate_delta i).2.1.card_affine a n
    rw [ha,(ht.iterate_delta j).2.2.1,(hs.iterate_delta i).2.2.1] at hc
    exact hc.symm
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl,by omega,he⟩
    | succ j =>
      rw [iterate_succ_apply'] at he
      have h' : Primitive (l+j+1) S := by rwa [show l+j+1=k by omega]
      exact (h'.no_parent hs.1 (ht.iterate_delta j) he).elim
  | succ i ih =>
    rw [iterate_succ_apply'] at he
    cases j with
    | zero =>
      have h' : Primitive (k+i+1) T := by rwa [show k+i+1=l by omega]
      exact (h'.no_parent ht.1 (hs.iterate_delta i)
        (Equivalent.symm (delta_valid (hs.iterate_delta i).1) he)).elim
    | succ j =>
      rw [iterate_succ_apply'] at he
      have hu := he.delta_cancel (hs.iterate_delta i).1
        (ht.iterate_delta j).1 (ht.iterate_delta j).2.1
      obtain ⟨hi,hk,h⟩ := ih hu (by omega)
      exact ⟨congrArg Nat.succ hi,hk,h⟩

end Early.Cover
