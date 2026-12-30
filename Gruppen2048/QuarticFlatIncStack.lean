module

public import Gruppen2048.QuarticFlatIncColumns

/-! Interpret a list of packed pairs as the image of a product map. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {d m : ℕ} {A : V ≃ₗ[F] Vec d} {B : W ≃ₗ[F] Vec m}
    {Z : V →ₗ[F] W} {D : V →ₗ[F] V} {T : W →ₗ[F] W}
    {Y : Submodule F W} {xs ys zs ds ts : List ℕ}

open Fold

theorem packed {x : ℕ} (h : x < 2 ^ m) (y : ℕ) :
    x + (y <<< m) = catBits m x y := by
  rw [add_comm,Nat.shiftLeft_add_eq_or_of_lt h,catBits,Nat.mod_eq_of_lt h]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_shiftLeft]
  by_cases hi : m ≤ i
  · rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide +kernel) hi))]
    simp
  simp [hi]

theorem unit_span {n : ℕ} {a : List ℕ} (L : V →ₗ[F] Vec n) (hl : a.length = d)
    (hu : ∀ p : Fin d, L (A.symm (unit p)) = unpack n a[p.val]!) :
    Submodule.span F (Pairing.values n a) = LinearMap.range L := by
  apply le_antisymm (Submodule.span_le.mpr ?_)
  · rintro _ ⟨v,rfl⟩
    rw [← sum_coord_unit A v,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    have hi : i.val < a.length := by rw [hl]; exact i.isLt
    exact Submodule.subset_span ⟨_,by rw [getElem!_pos a i.val hi]; exact List.getElem_mem hi,(hu i).symm⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
  refine ⟨A.symm (unit ⟨i,hl ▸ hi⟩),?_⟩
  rw [hu]
  simp only [getElem!_pos a i hi]

theorem stack_span (hz : Cols A B Z zs) (hd : Cols A A D ds) :
    Submodule.span F (Pairing.values (m+d) (stack m zs ds)) =
      (LinearMap.range (Z.prod D)).map (catMap B.toLinearMap A.toLinearMap) := by
  rw [← LinearMap.range_comp]
  refine unit_span (A := A) _ (by simp [stack,hz.len,hd.len]) ?_
  intro p
  have hi : p.val < zs.length := by rw [hz.len]; exact p.isLt
  have hj : p.val < ds.length := by rw [hd.len]; exact p.isLt
  have hk : p.val < (stack m zs ds).length := by simp [stack,hz.len,hd.len]
  have hl := hz.unit_eq p
  have hr := hd.unit_eq p
  rw [getElem!_pos zs p.val hi] at hl
  rw [getElem!_pos ds p.val hj] at hr
  rw [getElem!_pos (stack m zs ds) p.val hk]
  simp only [stack,List.getElem_map,List.getElem_zip]
  rw [packed (hz.bound _ (List.getElem_mem hi))]
  exact (unpack_cat B.toLinearMap A.toLinearMap hl.symm hr.symm).symm

theorem pad_span (A : V ≃ₗ[F] Vec d) (hy : Span B Y ys) :
    Submodule.span F (Pairing.values (m+d) ys) =
      (Y.map (LinearMap.inl F W V)).map (catMap B.toLinearMap A.toLinearMap) := by
  let L := (catMap B.toLinearMap A.toLinearMap).comp (LinearMap.inl F W V)
  have he (v : W) (x : ℕ) (hx : x ∈ ys) (h : B v = unpack m x) :
      unpack (m+d) x = L v := by
    have e := unpack_cat B.toLinearMap A.toLinearMap h.symm
      (show unpack d 0 = A.toLinearMap 0 by rw [map_zero,unpack_zero])
    rw [← packed (hy.bound x hx)] at e
    rw [Nat.zero_shiftLeft,add_zero] at e
    exact e
  have hs : Pairing.values (m+d) ys = L '' (vectors B ys) := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hh := B.apply_symm_apply (unpack m x)
      exact ⟨_,⟨x,hx,hh⟩,(he _ _ hx hh).symm⟩
    rintro ⟨v,⟨x,hx,hv⟩,rfl⟩
    exact ⟨_,hx,he _ _ hx hv⟩
  rw [hs,← Submodule.map_span,hy.eq,← Submodule.map_comp]

end Gruppen2048.Binary.Fourth.Flat.Incidence
