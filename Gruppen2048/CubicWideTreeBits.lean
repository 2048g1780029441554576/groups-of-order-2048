module

public import Gruppen2048.CubicWideTree
public import Gruppen2048.CubicFoldKron
public import Gruppen2048.CubicSupportBase

/-! Bit certificates for two-sided equivalences of matrix spaces. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Moment.Tree

open Gruppen2048.Binary.Third.Interval Pairing

variable {d e h : ℕ} {Z : First h} {C : First e} {zs cs : List ℕ}

def cols (h e : ℕ) (zs cs : List ℕ) : List ℕ :=
  (List.range (h*e)).map fun j => Fold.kron h e zs[j/e]! (Wide.row cs (j%e))

theorem cols_get (zs cs : List ℕ) (a : Fin h) (i : Fin e) :
    (cols h e zs cs)[(finProdFinEquiv (a,i)).val]! =
      Fold.kron h e zs[a.val]! (Wide.row cs i.val) := by
  have hi : (finProdFinEquiv (a,i)).val < (List.range (h*e)).length := by
    rw [List.length_range]
    exact (finProdFinEquiv (a,i)).isLt
  rw [cols,map_bang _ hi,show (List.range (h*e))[(finProdFinEquiv (a,i)).val]! =
    (finProdFinEquiv (a,i)).val by rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem_range]; rfl,finProdFinEquiv_apply_val,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt),Nat.div_eq_of_lt i.isLt,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]

theorem decode_basis (a : Fin h) (i : Fin e) (x : Vec e) :
    decode h e (unit (finProdFinEquiv (a,i))) x = x i • unit a := by
  funext b
  change (∑ j, (unit (finProdFinEquiv (a,i)) : Vec (h*e)) (finProdFinEquiv (b,j)) * x j) = _
  by_cases hb : b = a
  · subst b
    simp [unit]
  · simp [unit,Ne.symm hb]

theorem transform_unit (hz : Encodes Z zs) (hc : Encodes C cs) (p : Fin (h*e)) :
    decode h e (unpack (h*e) (cols h e zs cs)[p.val]!) =
    twoSided Z C (decode h e (unit p)) := by
  obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective p
  refine lift_hom_ext fun j => funext fun b => ?_
  rw [← unit_single_id,cols_get,decode_unit,Fold.unpack_kron,Support.row_bit hc.1]
  change _ = Z (decode h e (unit (finProdFinEquiv (a,i))) (C (unit j))) b
  rw [decode_basis,map_smul,hz.2.2,hc.2.2,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem transform (hz : Encodes Z zs) (hc : Encodes C cs) (x : ℕ) :
    squareOf h e (applyBits (cols h e zs cs) x) = twoSided Z C (squareOf h e x) := by
  rw [squareOf,squareOf,unpack_applyBits (n := h*e) (by simp [cols]),map_sum]
  conv_rhs => rw [← vec_units (unpack (h*e) x),map_sum,map_sum]
  simp only [map_smul,transform_unit hz hc]

def space (h e : ℕ) (ws : List ℕ) : Submodule F (Mats e h) :=
  (spanOf (h*e) ws).map (decode h e).toLinearMap

theorem space_eq (h e : ℕ) (ws : List ℕ) :
    space h e ws = Submodule.span F {v | v ∈ ws.map (squareOf h e)} := by
  rw [space,spanOf,Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_image,Set.mem_ofPred,List.mem_map]
  exact ⟨fun ⟨_,⟨y,hy,rfl⟩,hx⟩ => ⟨y,hy,hx⟩,fun ⟨y,hy,hx⟩ => ⟨_,⟨y,hy,rfl⟩,hx⟩⟩

theorem space_cons (h e x : ℕ) (ws : List ℕ) :
    space h e (x::ws) = space h e ws ⊔ Submodule.span F {squareOf h e x} := by
  rw [space_eq,space_eq,← Submodule.span_union]
  congr 1
  ext v
  simp

theorem space_append (h e : ℕ) (ws vs : List ℕ) :
    space h e (ws ++ vs) = space h e ws ⊔ space h e vs := by
  rw [space_eq,space_eq,space_eq,← Submodule.span_union]
  congr 1
  ext v
  simp

theorem space_transform (hz : Encodes Z zs) (hc : Encodes C cs) (ws : List ℕ) :
    space h e (ws.map (applyBits (cols h e zs cs))) =
      (space h e ws).map (twoSided Z C).toLinearMap := by
  rw [space_eq,space_eq,Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_image,Set.mem_ofPred,List.mem_map,LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(transform hz hc _).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,transform hz hc _⟩

theorem space_rank {ws : List ℕ} (hw : ∀ x ∈ ws, x < 2^(h*e)) :
    Module.finrank F (space h e ws) = bitRank ws := by
  rw [space,LinearEquiv.finrank_map_eq,spanOf_finrank hw]

#print axioms space_transform

end Gruppen2048.Binary.Third.Moment.Tree
