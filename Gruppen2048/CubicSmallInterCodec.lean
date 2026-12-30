module

public import Gruppen2048.CubicSmallInterSum
public import Gruppen2048.CubicSmallInterMix

/-! Encode rectangular matrices by consecutive columns, least significant
column first. Apply the intertwining equations in these coordinates. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Inter

open Pairing Wide Support

variable {t h q : ℕ} {Y : First t} {Z : First h} {ys zs : List ℕ}

noncomputable def matrix (t h : ℕ) : Map t h ≃ₗ[F] Vec (t*h) where
  toFun p i := p (unit (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  invFun v := liftCombine fun j k => v (finProdFinEquiv (j,k))
  left_inv p := by
    refine lift_hom_ext fun j => ?_
    rw [liftCombine_single,← Interval.unit_single_id]
    funext k
    simp
  right_inv v := by
    funext i
    simp only [Interval.unit_single_id,liftCombine_single,Prod.mk.eta,Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matrix_apply (p : Map t h) (i : Fin t) (j : Fin h) :
    matrix t h p (finProdFinEquiv (i,j)) = p (unit i) j := by
  simp only [matrix,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]

theorem digit (x : ℕ) (i : Fin t) (j : Fin h) :
    unpack h (digits h t x)[i.val]! j = unpack (t*h) x (finProdFinEquiv (i,j)) := by
  conv_rhs => rw [unpack,finProdFinEquiv_apply_val]
  induction t generalizing x with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    cases i using Fin.cases with
    | zero =>
      rw [digits,Fin.val_zero,List.getElem!_cons_zero,mod_unpacked]
      simp [unpack]
    | succ i =>
      rw [digits,Fin.val_succ,List.getElem!_cons_succ,ih,Nat.testBit_shiftRight]
      simp [Nat.mul_succ,Nat.add_comm,Nat.add_left_comm]

theorem decoded {p : Map t h} {x : ℕ} (hx : matrix t h p = unpack _ x) (i : Fin t) :
    p (unit i) = unpack h (digits h t x)[i.val]! := by
  funext j
  rw [digit,← hx,matrix_apply]

theorem applied {p : Map t h} {x : ℕ} (hx : matrix t h p = unpack _ x) (w : ℕ) :
    p (unpack t w) = unpack h (applyBits (digits h t x) w) := by
  rw [unpack_applyBits (digits_length h t x),← vec_units (unpack t w),map_sum]
  simp only [map_smul,decoded hx,vec_units]

theorem encode (p : Map t h) (cs : Fin t → ℕ) (he : ∀ i, p (unit i) = unpack h (cs i)) :
    matrix t h p = unpack (t*h) (packList h (List.ofFn fun i => cs i % 2^h)) := by
  have hh : ∀ y ∈ List.ofFn (fun i => cs i % 2^h), y < 2^h := by
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hd := digits_pack hh
  rw [List.length_ofFn] at hd
  funext a
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
  rw [matrix_apply,← digit,hd,getElem!_pos _ _ (by simp),List.getElem_ofFn,mod_unpacked,he]

def gap (Y : First t) (Z : First h) : Map t h →ₗ[F] Map t h where
  toFun p := Z.toLinearMap.comp p + p.comp Y.toLinearMap
  map_add' p u := by rw [LinearMap.comp_add,LinearMap.add_comp];abel
  map_smul' c p := by rw [LinearMap.comp_smul,LinearMap.smul_comp,smul_add,RingHom.id_apply]

theorem gap_iff (p : Map t h) : p ∈ LinearMap.ker (gap Y Z) ↔ Holds Y Z p := by
  rw [LinearMap.mem_ker,show gap Y Z p = Z.toLinearMap.comp p - p.comp Y.toLinearMap from
    (deltaWords_sub_eq_add _ _).symm,sub_eq_zero]
  exact ⟨fun he v => LinearMap.congr_fun he v,fun he => LinearMap.ext he⟩

def gapWord (t h : ℕ) (ys zs : List ℕ) (x : ℕ) :=
  let cs := digits h t x
  packList h (List.ofFn fun i : Fin t =>
    (applyBits zs cs[i.val]! ^^^ applyBits cs ys[i.val]!) % 2^h)

theorem gap_eq (hy : Encodes Y ys) (hz : Encodes Z zs) {p : Map t h} {x : ℕ}
    (hx : matrix t h p = unpack _ x) :
    matrix t h (gap Y Z p) = unpack (t*h) (gapWord t h ys zs x) := by
  apply encode
  intro i
  change Z (p (unit i)) + p (Y (unit i)) = _
  rw [decoded hx,hy.2.2 i,applied hx,unpack_xor,hz.apply]

#print axioms gap_eq

end Gruppen2048.Binary.Third.Small.Inter
