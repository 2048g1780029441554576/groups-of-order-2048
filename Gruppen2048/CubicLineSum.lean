module

public import Gruppen2048.CubicLineKey

/-! Eine disjunkte Zerlegung jeder Fixpunktzahl nach dem Rang.
Die Beiträge von Rang eins können mit zwei Bitvektoren indiziert werden. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

open Intrinsic

variable {d e : ℕ} {P : First d}

namespace LineKey

instance finite (P : First d) : Finite (LineKey P) := by
  have : Finite (Covec d) :=
    Finite.of_injective (fun m : Covec d => (m : Vec d → F)) DFunLike.coe_injective
  exact Finite.of_injective _ tensor_inj

def one (he : 0 < e) (a : LineKey P) :
    {u : TensorKey P e // Module.finrank F (tensorRows u.t) = 1} :=
  ⟨a.asKey he,a.rank⟩

theorem one_bijective (he : 0 < e) (P : First d) :
    Function.Bijective (one (P := P) he) := by
  constructor
  · intro a b h
    exact tensor_inj (congrArg (fun u => u.val.t) h)
  · rintro ⟨u,h⟩
    obtain ⟨a,ha⟩ := complete u h
    refine ⟨a,Subtype.ext ?_⟩
    have hh : ∀ v w : TensorKey P e, v.t = w.t → v = w := by
      rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ h
      cases h
      rfl
    exact hh _ _ ha

end LineKey

namespace Intrinsic

noncomputable def lineSum (he : 0 < e) (P : First d) : ℕ :=
  let := Fintype.ofFinite (LineKey P)
  ∑ a : LineKey P, (a.asKey he).value

open scoped Classical in
noncomputable def higherSum (e : ℕ) (P : First d) : ℕ :=
  let := Fintype.ofFinite (TensorKey P e)
  ∑ u : {u : TensorKey P e // Module.finrank F (tensorRows u.t) ≠ 1}, u.val.value

theorem tensor_split (he : 0 < e) (P : First d) :
    tensorSum e P = lineSum he P + higherSum e P := by
  classical
  let := Fintype.ofFinite (TensorKey P e)
  let := Fintype.ofFinite (LineKey P)
  let p := fun u : TensorKey P e => Module.finrank F (tensorRows u.t) = 1
  let i := Equiv.ofBijective _ (LineKey.one_bijective he P)
  unfold tensorSum lineSum higherSum
  rw [← Fintype.sum_subtype_add_sum_subtype p TensorKey.value]
  congr 1
  · exact (Equiv.sum_comp i (fun u => u.val.value)).symm


noncomputable def lineMass (he : 0 < e) (xs : List (First d × ℕ)) : ℕ :=
  (xs.map (fun x => x.2 * lineSum he x.1)).sum

noncomputable def higherMass (e : ℕ) (xs : List (First d × ℕ)) : ℕ :=
  (xs.map (fun x => x.2 * higherSum e x.1)).sum

theorem mass_split (he : 0 < e) (xs : List (First d × ℕ)) :
    (xs.map (fun x => x.2 * tensorSum e x.1)).sum = lineMass he xs + higherMass e xs := by
  unfold lineMass higherMass
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [tensor_split he,mul_add]
    omega

theorem profile_split (hs : d+e+1 = 11) (hd : 4 ≤ d) (he : 0 < e)
    {xs : List (First d × ℕ)} (hx : ClassList xs) :
    profileCount [d,e,1] = (lineMass he xs + higherMass e xs) / frames d d := by
  rw [profile_tensor hs hd he hx,tensorFormula,mass_split he]

theorem line_lower (hs : d+e+1 = 11) (hd : 4 ≤ d) (he : 0 < e)
    {xs : List (First d × ℕ)} (hx : ClassList xs) :
    lineMass he xs / frames d d ≤ profileCount [d,e,1] := by
  rw [profile_split hs hd he hx]
  exact Nat.div_le_div_right (Nat.le_add_right _ _)

end Intrinsic

end Gruppen2048.Binary.Third
