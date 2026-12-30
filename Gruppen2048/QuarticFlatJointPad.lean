module

public import Gruppen2048.QuarticFlatJointPile

/-! Columns for the slack variables, their copies at every relation, and the lift correction. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {d m k b r : ℕ} {ps : Places} {ts : List Test}
    {g : BasisChange d} {C : Covec d} {X : Floor d r} {K : BasisChange k} {M : Marks d k}
    {t : Term k}
    {fs as us zs ns bs : List ℕ} {x c : ℕ}

variable {hp : GoodPlaces d m ps}

noncomputable def encoded (hp : GoodPlaces d m ps) (ts : List Test)
    (g : BasisChange d) (C : Covec d) (X : Floor d r) (K : BasisChange k) (M : Marks d k)
    (t : Term k) :=
  (encodeOut hp ts k t.rows.length).comp (matrix g C X K M t)

theorem pad_zero (hp : GoodPlaces d m ps) (ts : List Test)
    {w : ℕ} {u : supportSpace g C M} (h : coeffCodec hp u.val = unpack m w) :
    unpack (width m t.rows.length k ts.length) (combine m t.rows.length k w 0 0 0 0) =
      encoded hp ts g C X K M t (u,0,0,0,0,0) := by
  have he : matrix g C X K M t (u,0,0,0,0,0) = (u.val,0,0,0,0) := by
    simp [matrix,defect,deltaWords_sub_eq_add]
    exact ⟨rfl,rfl⟩
  rw [encoded,LinearMap.comp_apply,he]
  apply combine_eq hp ts <;> simp [h]

noncomputable def atIndex {V : Type} [AddCommGroup V] [Module F V] (i : Fin b) :
    V →ₗ[F] (Fin b → V) where
  toFun x j := if i = j then x else 0
  map_add' x y := by funext j; by_cases h : i = j <;> simp [h]
  map_smul' c x := by funext j; by_cases h : i = j <;> simp [h]

theorem atIndex_sum {V : Type} [AddCommGroup V] [Module F V] (f : Fin b → V) :
    ∑ i, atIndex i (f i) = f := by
  funext j
  rw [Finset.sum_apply]
  simp [atIndex]

theorem pad_left (hp : GoodPlaces d m ps) (ts : List Test) (i : Fin t.rows.length)
    {w : ℕ} {u : X.val} (h : coeffCodec hp u.val = unpack m w) (hb : w < 2 ^ m) :
    unpack (width m t.rows.length k ts.length)
      (combine m t.rows.length k 0 (w <<< (i.val*m)) 0 0 0) =
      encoded hp ts g C X K M t (0,atIndex i u,0,0,0,0) := by
  have he : matrix g C X K M t (0,atIndex i u,0,0,0,0) =
      (0,(fun j => if i = j then u.val else 0),0,0,0) := by
    simp [matrix,defect,atIndex,deltaWords_sub_eq_add,apply_ite Subtype.val]
    rfl
  rw [encoded,LinearMap.comp_apply,he]
  apply combine_eq hp ts
  all_goals first | exact pile_one hp i h hb | simp

theorem pad_right (hp : GoodPlaces d m ps) (ts : List Test) (i : Fin k)
    {w : ℕ} {u : X.val} (h : coeffCodec hp u.val = unpack m w) (hb : w < 2 ^ m) :
    unpack (width m t.rows.length k ts.length)
      (combine m t.rows.length k 0 0 (w <<< (i.val*m)) 0 0) =
      encoded hp ts g C X K M t (0,0,atIndex i u,0,0,0) := by
  have he : matrix g C X K M t (0,0,atIndex i u,0,0,0) =
      (0,0,(fun j => if i = j then u.val else 0),0,0) := by
    simp [matrix,defect,atIndex,deltaWords_sub_eq_add,apply_ite Subtype.val]
    rfl
  rw [encoded,LinearMap.comp_apply,he]
  apply combine_eq hp ts
  all_goals first | exact pile_one hp i h hb | simp

theorem pad_lift (hp : GoodPlaces d m ps) (ts : List Test)
    (hf : Represents (coeffCodec hp) (changeCoeffs g 1) fs)
    {w : ℕ} {u : X.val} (h : coeffCodec hp u.val = unpack m w) :
    unpack (width m t.rows.length k ts.length)
      (combine m t.rows.length k 0 0 0 (applyBits (deltaWords m fs) w) 0) =
      encoded hp ts g C X K M t (0,0,0,u,0,0) := by
  have he : matrix g C X K M t (0,0,0,u,0,0) = (0,0,0,Incidence.shift g u.val,0) := by
    simp [matrix,defect]
    exact ⟨rfl,rfl⟩
  rw [encoded,LinearMap.comp_apply,he]
  apply combine_eq hp ts
  all_goals first | exact ((of_rep hf).delta.apply h).symm | simp

end Gruppen2048.Binary.Fourth.Flat.Joint
