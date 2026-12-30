module

public import Gruppen2048.CubicWideRootWeight
public import Gruppen2048.CubicWideMinimal

/-! A minimal solution plane contributes one ordered family for every
choice of final basis. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d r h : ℕ} (s : Family d r) (h : ℕ)

abbrev MinimalPlanes := {U : Planes s h // Minimal (datum U)}

noncomputable def basedPlane (u : MinimalPlanes s h × First h) : RootAbove h (asMiddle s) :=
  ⟨⟨(1,u.2) • forget (datum u.1.val),(minimal_move _ _).mpr u.1.property⟩,
    Subtype.ext (movedSpace_one _)⟩

theorem basedPlane_bijective : Function.Bijective (basedPlane s h) := by
  constructor
  · rintro ⟨U,Z⟩ ⟨V,Y⟩ he
    have hh : ((1 : First d),Z) • forget (datum U.val) =
        ((1 : First d),Y) • forget (datum V.val) :=
      congrArg (fun x : RootAbove h (asMiddle s) => x.val.val) he
    have hx : ((1 : First d),Y⁻¹*Z) • forget (datum U.val) = forget (datum V.val) := by
      have hy := congrArg (fun b => ((1 : First d),Y)⁻¹ • b) hh
      rw [inv_smul_smul,← mul_smul] at hy
      simpa only [Prod.inv_mk,Prod.mk_mul_mk,inv_one,one_mul] using hy
    obtain ⟨Q,hQ⟩ := (move_iff _ _ _).mp hx
    let D := datum V.val
    let j : Σ W : Planes s h, Arrows (datum W) D := ⟨U.val,⟨(1,Q,Y⁻¹*Z),hQ⟩⟩
    let k : Σ W : Planes s h, Arrows (datum W) D := ⟨V.val,⟨1,Datum.Admits.refl D⟩⟩
    have hj : j = k := (parentMap_bijective s D).injective (Subtype.ext rfl)
    have hu : U = V := Subtype.ext (congrArg Sigma.fst hj)
    have hz : Y⁻¹*Z = 1 := congrArg (fun x => x.2.val.2.2) hj
    exact Prod.ext hu (inv_mul_eq_one.mp hz).symm
  · intro a
    let D := a.val.val.rep
    have he : middleSpace D.s = middleSpace s :=
      (congrArg Base.E (Base.forget_rep a.val.val)).trans (congrArg Subtype.val a.property)
    let p : ParentMaps s D.s := ⟨1,(movedSpace_one _).trans he.symm⟩
    obtain ⟨⟨U,⟨⟨P,Q,Z⟩,hp⟩⟩,hu⟩ := (parentMap_bijective s D).surjective p
    have hP : P = 1 := congrArg Subtype.val hu
    subst P
    have hh : ((1 : First d),Z) • forget (datum U) = a.val.val :=
      ((move_iff _ D _).mpr ⟨Q,hp⟩).trans (Base.forget_rep _)
    have hm : Minimal (datum U) :=
      (minimal_move _ ((1 : First d),Z)).mp (by rw [hh]; exact a.val.property)
    exact ⟨(⟨U,hm⟩,Z),Subtype.ext (Subtype.ext hh)⟩

theorem rootWeight_planes :
    rootWeight h (asMiddle s) = Nat.card (MinimalPlanes s h) * frames h h := by
  rw [rootWeight,← Nat.card_congr (Equiv.ofBijective _ (basedPlane_bijective s h)),
    Nat.card_prod,basis_count]

#print axioms rootWeight_planes

end Gruppen2048.Binary.Third.Wide
