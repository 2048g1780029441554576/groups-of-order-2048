module

public import Gruppen2048.CubicWideBlock
public import Gruppen2048.CubicReps

/-! Class averaging on the complementary summand, with the remaining
rectangular block reduced modulo its changes by shears. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d e r n : ℕ} {s : Family d e} {I : Type} {E : Split d r n}
  {a : I → First r}

instance finiteLower (r n : ℕ) : Finite (Lower r n) :=
  Finite.of_injective (fun b : Lower r n => (b : Vec r → Vec n)) DFunLike.coe_injective

def shift (a : First r) (c : First n) (x : Lower r n) : Lower r n :=
  c.toLinearMap.comp x + x.comp a.toLinearMap

namespace BlockData

variable (D : BlockData s E a)

def change (f : First n) (t : Lower r n) : parent s :=
  ⟨block E 1 f t,(D.iff _).mpr (by
    obtain ⟨i,hi⟩ := (D.iff 1).mp (Subgroup.one_mem _)
    exact ⟨i,fun x => by rw [block_apply]; exact hi x⟩)⟩

theorem conj (i : I) (c : First n) (b : Lower r n) (f : First n) (t : Lower r n) :
    IsConj (D.element i c b) (D.element i (f*c*f⁻¹)
      (f.toLinearMap.comp b + shift (a i) (f*c*f⁻¹) t)) := by
  apply isConj_iff.mpr
  refine ⟨D.change f t,?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply E.injective
  change E (block E 1 f t (block E (a i) c b x)) =
    E (block E (a i) (f*c*f⁻¹) _ (block E 1 f t x))
  have h1 (v : Vec r) : (1 : First r) v = v := rfl
  have hn (v : Vec n) : f⁻¹ (f v) = v := f.symm_apply_apply _
  simp only [block_apply,h1,shift,LinearMap.add_apply,LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap,map_add,mul_apply_eq_comp,hn]
  congr 1
  let z := f (c (f⁻¹ (t (E x).1)))
  calc
    _ = t ((a i) (E x).1) + (f (b (E x).1) + f (c (E x).2)) + (z + z) := by
      rw [twice,add_zero]
    _ = _ := by unfold z; abel

theorem shift_score (h : ℕ) (i : I) (c : First n) (b t : Lower r n) :
    parentScore h (D.element i c (b + shift (a i) c t)) =
      parentScore h (D.element i c b) := by
  have h1 : (1 : First n).toLinearMap.comp b = b := by rfl
  simpa only [one_mul,inv_one,mul_one,h1] using
    (parentScore_conj h _ _ (D.conj i c b 1 t)).symm

noncomputable def lowerSum (h : ℕ) (i : I) (c : First n) : ℕ :=
  let := Fintype.ofFinite (Lower r n)
  ∑ b : Lower r n, parentScore h (D.element i c b)

def leftChange (f : First n) : Equiv.Perm (Lower r n) where
  toFun b := f.toLinearMap.comp b
  invFun b := f.symm.toLinearMap.comp b
  left_inv b := LinearMap.ext fun x => f.symm_apply_apply (b x)
  right_inv b := LinearMap.ext fun x => f.apply_symm_apply (b x)

theorem lowerSum_conj (h : ℕ) (i : I) (c c' : First n) (hc : IsConj c c') :
    D.lowerSum h i c = D.lowerSum h i c' := by
  obtain ⟨f,rfl⟩ := isConj_iff.mp hc
  let := Fintype.ofFinite (Lower r n)
  unfold lowerSum
  rw [← Equiv.sum_comp (leftChange f) (fun b => parentScore h (D.element i (f*c*f⁻¹) b))]
  refine Finset.sum_congr rfl fun b _ => ?_
  change _ = parentScore h (D.element i (f*c*f⁻¹) (f.toLinearMap.comp b))
  simpa only [shift,LinearMap.comp_zero,LinearMap.zero_comp,add_zero] using
    parentScore_conj h _ _ (D.conj i c b f 0)

variable [Fintype I]

theorem parentMass_eq (h : ℕ) {xs : List (First n × ℕ)} (hc : ClassList xs) :
    parentMass s h = ∑ i : I, (xs.map fun p => p.2 * D.lowerSum h i p.1).sum := by
  let := Fintype.ofFinite (parent s)
  let := Fintype.ofFinite (Lower r n)
  let := bases n
  let f := Equiv.ofBijective _ D.bijective
  rw [parentMass_scores,← Equiv.sum_comp f (parentScore h),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,← hc.sum_eq _ (D.lowerSum_conj h i)]
  rfl

include D in
theorem parent_card_eq : Nat.card (ParentMaps s s) =
    Fintype.card I * (frames n n * 2^(r*n)) := by
  let := finite_basis n
  change Nat.card (parent s) = _
  rw [← Nat.card_congr (Equiv.ofBijective _ D.bijective),Nat.card_prod,Nat.card_prod,
    basis_count,Nat.card_eq_fintype_card (α := I),Module.natCard_eq_pow_finrank (K := F),
    Nat.card_zmod,Module.finrank_linearMap,Interval.finrank_vec_frames,Interval.finrank_vec_frames]

end BlockData

end Gruppen2048.Binary.Third.Wide
