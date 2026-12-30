module

public import Gruppen2048.CubicSmallInterElim

/-! The projected shear columns are linear in the quotient map. It
therefore suffices to check their values on the intertwiner basis. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Inter

open Pairing Wide Wide.Three Support

variable {n t h q m d e : ℕ} {Y : First t} {P : First d} {Z : First h} {rs gs zs : List ℕ}
    {ps : Places} {s : Family d e} {D : Codes} {tab : ℕ → ℕ × ℕ}

def transfer (p : Map t h) : Forms d t →ₗ[F] Forms d h where
  toFun a i := p (a i)
  map_add' a b := by funext i; exact map_add p _ _
  map_smul' c a := by funext i;exact map_smul p _ _

theorem transfer_tensor (p : Map t h) (v : Vec t) (c : Coeffs d) :
    transfer p (tensor v c) = tensor (p v) c := by
  funext i
  exact map_smul p _ _

def main (T : Universal s t) : Datum d e t := ⟨s,T.S,T.B,T.ok,T.full⟩

def response (T : Universal s t) (i : Fin d) (k : Fin e) :
    Map t h →ₗ[F] Forms d h where
  toFun p := transfer p (shear (main T) i k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem response_onto (T : Universal s t) (i : Fin d) (k : Fin e) (p : Onto t h) :
    response T i k p.val = shear (model T p) i k := by
  change transfer p.val (shear (main T) i k) = _
  rw [shear,map_add,map_sum,shear]
  simp only [transfer_tensor]
  rfl

def raw (d t h n : ℕ) (ps : Places) (D : Codes) (w i k : ℕ) :=
  let cs := digits h t w
  shearWord d h n ps (comp cs D.ss) (D.bs.map (comp cs)) i k

variable (M : Setup s t D tab)

theorem raw_eq (hp : GoodPlaces d n ps) (p : Map t h) {w : ℕ}
    (hw : matrix t h p = unpack _ w) (i : Fin d) (k : Fin e) :
    codec hp h (response M.T i k p) = unpack _ (raw d t h n ps D w i.val k.val) := by
  let cs := digits h t w
  have ha : p (M.T.S (unit k)) = unpack h ((comp cs D.ss)[k.val]!) := by
    rw [comp,map_bang _ (lt_of_lt_of_eq k.isLt M.mat.hS.len.symm),← applied hw,← M.mat.hS.eq]
  have hb (l : Fin d) : p (M.T.B (unit l) (unit k)) =
      unpack h (((D.bs.map (comp cs))[l.val]!)[k.val]!) := by
    rw [map_bang _ (lt_of_lt_of_eq l.isLt M.mat.hB.len.symm),comp,
      map_bang _ (lt_of_lt_of_eq k.isLt (M.mat.hB.row l).symm),← applied hw,← M.mat.hB.eq]
  change codec hp h (transfer p (shear (main M.T) i k)) = _
  rw [shear,map_add,map_sum,map_add,map_sum,raw,shearWord,unpack_xor,xorAll_eq,
    transfer_tensor]
  refine congrArg₂ (· + ·) (monomialWord_eq hp i i _ ha) ?_
  exact Finset.sum_congr rfl fun l _ =>
    (congrArg (codec hp h) (transfer_tensor p _ _)).trans (monomialWord_eq hp i l _ (hb l))

def coeffs (d e t h n : ℕ) (ps : Places) (D : Codes) (xs : Fin (h*n) → ℕ) (bs : Fin q → ℕ) :=
  fun (i : Fin d) (k : Fin e) (a : Fin q) =>
    applyBits (List.ofFn xs) (raw d t h n ps D (bs a) i.val k.val)

variable (B : Vec q ≃ₗ[F] LinearMap.ker (gap Y Z)) {bs : Fin q → ℕ}
    (hb : ∀ i, matrix t h (B (unit i)).val = unpack _ (bs i))

include hb in
theorem col_response (hp : GoodPlaces d n ps) (xs : Fin (h*n) → ℕ) (x : ℕ)
    (i : Fin d) (k : Fin e) :
    project (codec hp h) xs m (response M.T i k (B (unpack q x)).val) =
      unpack m (applyBits (List.ofFn (coeffs d e t h n ps D xs bs i k)) x) := by
  let L := ((project (codec hp h) xs m).comp (response M.T i k)).comp
    ((LinearMap.ker (gap Y Z)).subtype.comp B.toLinearMap)
  change L (unpack q x) = _
  rw [unpack_applyBits (List.length_ofFn),← vec_units (unpack q x),map_sum]
  simp only [vec_units]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul,getElem!_pos _ _ (by simp),List.getElem_ofFn]
  exact congrArg (_ • ·) (project_apply (codec hp h) xs (raw_eq M hp _ (hb a) i k))

include hb in
theorem weight (hp : GoodPlaces d n ps) (hr : SolveRows hp s rs) (hg : M.Good P Y)
    (hd : DualColumns P gs) (hc : Encodes Z zs) {xs : Fin (h*n) → ℕ}
    (hx : Projects m (constant e h n ps rs gs zs) xs) (x : ℕ)
    (ho : Function.Surjective (B (unpack q x)).val) :
    score (model M.T ⟨_,ho⟩) P = linearValue m
      ((columns (coeffs d e t h n ps D xs bs)).map fun c => applyBits c x) := by
  let p : Onto t h := ⟨_,ho⟩
  let π := project (codec hp h) xs m
  let cs := coeffs d e t h n ps D xs bs
  have he (i : Fin d) (k : Fin e) : π (shear (model M.T p) i k) =
      unpack m (applyBits (List.ofFn (cs i k)) x) := by
    rw [← response_onto]
    exact col_response M B hb hp xs x i k
  have hu : values m ((columns cs).map fun c => applyBits c x) =
      Set.range fun j : Fin d × Fin e => π (shear (model M.T p) j.1 j.2) := by
    ext v
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
      obtain ⟨i,k,rfl⟩ := (column_mem cs).mp hu
      exact ⟨(i,k),he i k⟩
    · rintro ⟨⟨i,k⟩,rfl⟩
      exact ⟨_,List.mem_map.mpr ⟨_,(column_mem cs).mpr ⟨i,k,rfl⟩,rfl⟩,(he i k).symm⟩
  rw [reduces M p hg ((gap_iff _).mp (B (unpack q x)).property) hp hr hd hc hx,
    linearValue,boundedRank_eq,hu]

#print axioms weight

end Gruppen2048.Binary.Third.Small.Inter
