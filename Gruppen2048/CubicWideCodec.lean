module

public import Gruppen2048.CubicWideRank
public import Gruppen2048.CubicCoeffWords
public import Gruppen2048.CubicFoldKron

/-! Block encoding of vector-valued forms and of their change of basis. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Pairing

variable {d m h : ℕ} {ps : Places}

noncomputable def codec (hp : GoodPlaces d m ps) (h : ℕ) :
    Forms d h ≃ₗ[F] Vec (h*m) where
  toFun a p := a (placesEquiv hp (finProdFinEquiv.symm p).2) (finProdFinEquiv.symm p).1
  invFun v q j := v (finProdFinEquiv (j,(placesEquiv hp).symm q))
  left_inv a := by
    funext q j
    simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  right_inv v := by
    funext p
    simp only [Equiv.symm_apply_apply,Prod.mk.eta,Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem codec_apply (hp : GoodPlaces d m ps) (a : Forms d h) (j : Fin h) (p : Fin m) :
    codec hp h a (finProdFinEquiv (j,p)) = a (placesEquiv hp p) j := by
  simp only [codec,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]

def tensor (v : Vec h) (a : Coeffs d) : Forms d h := fun q => toField (a q) • v

theorem diag_tensor (v : Vec h) (a : Coeffs d) (x : Vec d) :
    diag (tensor v a) x = toField (diag a x) • v := by
  rw [diag,diag,bil,bil,map_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [tensor,map_smul,smul_eq_mul,smul_smul]

theorem change_tensor (P : First d) (Z : First h) (v : Vec h) (a : Coeffs d) :
    changeColumns P Z (tensor v a) = tensor (Z v) (changeCoeffs P 1 a) := by
  apply diag_injective
  funext x
  rw [changeColumns_apply,diag_tensor,map_smul,diag_tensor]
  change _ = toField (diag (changeColumns P 1 a) x) • Z v
  rw [changeColumns_apply]
  rfl

theorem codec_tensor (hp : GoodPlaces d m ps) (v : Vec h) (a : Coeffs d)
    {x y : ℕ} (hx : v = unpack h x) (hy : coeffCodec hp a = unpack m y) :
    codec hp h (tensor v a) = unpack (h*m) (Fold.kron h m x y) := by
  funext i
  obtain ⟨⟨j,p⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [codec_apply,Fold.unpack_kron,← hx,← hy,mul_comm]
  rfl

theorem codec_unit (hp : GoodPlaces d m ps) (j : Fin h) (p : Fin m) :
    (codec hp h).symm (unit (finProdFinEquiv (j,p))) =
      tensor (unit j) ((coeffCodec hp).symm (unit p)) := by
  apply (codec hp h).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  obtain ⟨⟨k,q⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [codec_apply]
  change _ = (coeffCodec hp ((coeffCodec hp).symm (unit p))) q * unit j k
  rw [LinearEquiv.apply_symm_apply]
  simp only [unit,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  by_cases hj : j = k <;> by_cases hp : p = q <;> simp [hj,hp]

def tensorWords (h m : ℕ) (zs fs : List ℕ) : List ℕ :=
  (List.range (h*m)).map fun n => Fold.kron h m zs[n/m]! fs[n%m]!

theorem tensorWords_get (zs fs : List ℕ) (j : Fin h) (p : Fin m) :
    (tensorWords h m zs fs)[(finProdFinEquiv (j,p)).val]! =
      Fold.kron h m zs[j.val]! fs[p.val]! := by
  let i := finProdFinEquiv (j,p)
  have hi : i.val < (List.range (h*m)).length := by rw [List.length_range]; exact i.isLt
  have he : (List.range (h*m))[i.val]! = i.val := by simp
  have hdiv : i.val / m = j.val :=
    congrArg (fun x : Fin h × Fin m => x.1.val) (finProdFinEquiv.symm_apply_apply (j,p))
  have hmod : i.val % m = p.val :=
    congrArg (fun x : Fin h × Fin m => x.2.val) (finProdFinEquiv.symm_apply_apply (j,p))
  rw [tensorWords,map_bang _ hi,he,hdiv,hmod]

variable {P : First d} {Z : First h} {gs zs : List ℕ}

theorem changed_plus (P : First d) (Z : First h) (a : Forms d h) :
    (difference P Z + LinearMap.id : Forms d h →ₗ[F] Forms d h) a = changeColumns P Z a := by
  change a - changeColumns P Z a + a = _
  rw [deltaWords_sub_eq_add,add_comm a,add_assoc,deltaWords_add_self,add_zero]

theorem tensorWords_ok (hp : GoodPlaces d m ps) (hg : DualColumns P gs) (hz : Encodes Z zs) :
    Represents (codec hp h) (difference P Z + LinearMap.id)
      (tensorWords h m zs (coeffWords ps gs)) := by
  refine ⟨by simp [tensorWords],?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact Fold.kron_bound _ _ _ _
  · intro i
    obtain ⟨⟨j,p⟩,rfl⟩ := finProdFinEquiv.surjective i
    rw [changed_plus,codec_unit,change_tensor,tensorWords_get]
    exact codec_tensor hp _ _ (hz.2.2 j) ((coeffWords_ok hp hg).2.2 p)

def differences (h m : ℕ) (ps : Places) (gs zs : List ℕ) :=
  deltaWords (h*m) (tensorWords h m zs (coeffWords ps gs))

theorem differences_span (hp : GoodPlaces d m ps) (hg : DualColumns P gs) (hz : Encodes Z zs) :
    Submodule.span F (vectors (codec hp h) (differences h m ps gs zs)) =
      LinearMap.range (difference P Z) := by
  rw [differences,deltaWords_span (tensorWords_ok hp hg hz),add_sub_cancel_right]

#print axioms differences_span

end Gruppen2048.Binary.Third.Wide
