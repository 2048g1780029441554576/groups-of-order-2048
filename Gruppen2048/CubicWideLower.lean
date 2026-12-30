module

public import Gruppen2048.CubicWideBlockSum
public import Gruppen2048.CubicWideAverage

/-! A rank check for a spanning list in the quotient of the lower block
by the image of X ↦ cX + Xa. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Pairing

variable {d e r n : ℕ} {s : Family d e} {I : Type} {E : Split d r n}
  {a : I → First r}

noncomputable def lowerCodec (r n : ℕ) : Lower r n ≃ₗ[F] Vec (r*n) where
  toFun b k := b (unit (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
  invFun v := liftCombine fun (i : Fin r) (j : Fin n) => v (finProdFinEquiv (i,j))
  left_inv b := by
    apply lift_hom_ext
    intro i
    rw [liftCombine_single,← Interval.unit_single_id]
    simp only [Equiv.symm_apply_apply]
  right_inv v := by
    funext k
    dsimp only
    rw [Interval.unit_single_id,liftCombine_single,Prod.mk.eta,Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lowerCodec_apply (b : Lower r n) (i : Fin r) (j : Fin n) :
    lowerCodec r n b (finProdFinEquiv (i,j)) = b (unit i) j := by
  simp only [lowerCodec,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]

def shifts (a : First r) (c : First n) : Lower r n →ₗ[F] Lower r n where
  toFun := shift a c
  map_add' b t := by
    rw [shift,shift,shift,LinearMap.comp_add,LinearMap.add_comp,add_add_add_comm]
  map_smul' k x := by rw [shift,shift,LinearMap.comp_smul,LinearMap.smul_comp,smul_add]; rfl

def shiftWord (r n : ℕ) (as cs : List ℕ) (i j : ℕ) : ℕ :=
  Fold.kron r n (2^i) cs[j]! ^^^ Fold.kron r n (row as i) (2^j)

def shiftWords (r n : ℕ) (as cs : List ℕ) := table r n (shiftWord r n as cs)

theorem shiftWord_eq {a : First r} {c : First n} {as cs : List ℕ}
    (ha : Encodes a as) (hc : Encodes c cs) (i : Fin r) (j : Fin n) :
    lowerCodec r n (shift a c (matrixUnit i j)) = unpack (r*n) (shiftWord r n as cs i.val j.val) := by
  funext k
  obtain ⟨⟨p,q⟩,rfl⟩ := finProdFinEquiv.surjective k
  have hr : unpack r (row as i.val) p = a (unit p) i := by
    rw [ha.2.2 p]
    change (if (pack (fun z : ℕ => z.testBit i.val) as).testBit p.val then (1 : F) else 0) = _
    rw [pack_bit _ (lt_of_lt_of_eq p.isLt ha.1.symm)]
    rfl
  rw [lowerCodec_apply,shiftWord,unpack_xor,Pi.add_apply,Fold.unpack_kron,Fold.unpack_kron,hr,
    deltaWords_unpack_pow,deltaWords_unpack_pow,← hc.2.2]
  change (c (unit p i • unit j) + a (unit p) i • unit j) q = _
  rw [map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    show unit p i = unit i p by simp [unit,eq_comm]]

theorem shiftWords_le {a : First r} {c : First n} {as cs : List ℕ}
    (ha : Encodes a as) (hc : Encodes c cs) :
    Submodule.span F (vectors (lowerCodec r n) (shiftWords r n as cs)) ≤
      LinearMap.range (shifts a c) := by
  apply Submodule.span_le.mpr
  rintro v ⟨w,hw,hv⟩
  obtain ⟨i,hi,hu⟩ := List.mem_flatMap.mp hw
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
  let p : Fin r := ⟨i,List.mem_range.mp hi⟩
  let q : Fin n := ⟨j,List.mem_range.mp hj⟩
  exact ⟨matrixUnit p q,(lowerCodec r n).injective ((shiftWord_eq ha hc p q).trans hv.symm)⟩

noncomputable def lowerOf (r n w : ℕ) := (lowerCodec r n).symm (unpack (r*n) w)

theorem BlockData.lowerSum_words (D : BlockData s E a) (h : ℕ) (i : I) (c : First n)
    {as cs : List ℕ} (ha : Encodes (a i) as) (hc : Encodes c cs) (ws : List ℕ)
    (hr : boundedRank (r*n) (ws ++ shiftWords r n as cs) = r*n) :
    D.lowerSum h i c = 2^(r*n) *
      ((List.range (2^ws.length)).map (fun z =>
        parentScore h (D.element i c (lowerOf r n (applyBits ws z))))).sum / 2^ws.length := by
  let := Fintype.ofFinite (Lower r n)
  have he := average_words (lowerCodec r n) (fun b => parentScore h (D.element i c b))
    (LinearMap.range (shifts (a i) c)) (by
      rintro x _ ⟨t,rfl⟩
      exact D.shift_score h i c x t) ws _ (shiftWords_le ha hc) hr
  unfold lowerSum lowerOf
  rw [← he,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

#print axioms BlockData.lowerSum_words

end Gruppen2048.Binary.Third.Wide
