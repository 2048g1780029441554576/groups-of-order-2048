module

public import Gruppen2048.CubicWideAction
public import Gruppen2048.CubicSolveClasses
public import Gruppen2048.CubicSolveMove
public import Gruppen2048.CubicPlanesId

/-! Eliminate the last basis as well. Given a change of the parent and
a target datum, there is exactly one source solution space and exactly
one lift of the change to the chosen representatives. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Datum

variable {d e h : ℕ} {s t : Family d e}

abbrev Planes (s : Family d e) (h : ℕ) :=
  {U : Submodule F (solveSpace s) // Module.finrank F U = h}

noncomputable def pair (U : Planes s h) : SolvePairs s h :=
  (solveRange_surjective s U.val U.property).choose

theorem pair_range (U : Planes s h) : solveRange (pair U) = U.val :=
  (solveRange_surjective s U.val U.property).choose_spec

noncomputable def datum (U : Planes s h) : Datum d e h :=
  ⟨s,(pair U).val.1,(pair U).val.2,(pair U).property.1,(pair U).property.2⟩

abbrev Arrows (A D : Datum d e h) := {g : Changes3 d e h // A.Admits D g}

abbrev ParentMaps (s t : Family d e) :=
  {P : First d // movedSpace P (middleSpace s) = middleSpace t}

instance finiteParent (s t : Family d e) : Finite (ParentMaps s t) := by
  let := finite_basis d
  infer_instance

instance finiteArrows (A D : Datum d e h) : Finite (Arrows A D) := by
  let := finite_basis d
  let := finite_basis e
  let := finite_basis h
  infer_instance

instance finitePlanes (s : Family d e) (h : ℕ) : Finite (Planes s h) := by
  have : Finite (Scalars d e) := Interval.space_finite
  infer_instance

def parentMap (s : Family d e) (D : Datum d e h)
    (x : Σ U : Planes s h, Arrows (datum U) D) : ParentMaps s D.s :=
  ⟨x.2.val.1,(middle_match_iff _ _ _).mpr ⟨x.2.val.2.1,x.2.property.quad_eq⟩⟩

theorem lift_parent (s : Family d e) (D : Datum d e h) (P : First d) (Q : First e)
    (hq : ∀ x, Q (quad s x) = quad D.s (P x)) :
    ∃ U : Planes s h, ∃ Z : First h, (datum U).Admits D (P,Q,Z) := by
  let g := (solveMove P Q hq).toLinearMap.comp (solveMap D.ok)
  have hi : Function.Injective g := (solveMove P Q hq).injective.comp
    (solveMap_injective D.ok D.full)
  obtain ⟨p,hp⟩ := (solvePairsEquiv s h).surjective ⟨g,hi⟩
  let U : Planes s h := ⟨solveRange p,solveRange_finrank p⟩
  obtain ⟨Z,hS,hB⟩ := (solveRange_eq_iff (pair U) p).mp (pair_range U)
  have he : solveMap p.property.1 = g := congrArg Subtype.val hp
  refine ⟨U,Z,⟨hq,?_,?_⟩⟩
  · intro w
    change Z ((pair U).val.1 w) = D.S (Q w)
    rw [hS]
    funext i
    exact congrFun (LinearMap.congr_fun
      (congrArg (fun z : solveSpace s => z.val.1) (LinearMap.congr_fun he (LinearMap.proj i))) w) 0
  · intro x w
    change Z ((pair U).val.2 x w) = D.B (P x) (Q w)
    rw [hB]
    funext i
    exact congrFun (LinearMap.congr_fun (LinearMap.congr_fun
      (congrArg (fun z : solveSpace s => z.val.2) (LinearMap.congr_fun he (LinearMap.proj i))) x) w) 0

theorem parentMap_bijective (s : Family d e) (D : Datum d e h) :
    Function.Bijective (parentMap s D) := by
  constructor
  · rintro ⟨U,⟨⟨P,Q,Z⟩,hp⟩⟩ ⟨V,⟨⟨P',Q',Z'⟩,hq⟩⟩ he
    have hP : P = P' := congrArg Subtype.val he
    subst P'
    have hQ : Q = Q' := middle_match_unique s D.s P Q Q' hp.quad_eq hq.quad_eq
    subst Q'
    have hrel : (datum U).Admits (datum V) (1,1,Z'⁻¹*Z) := by
      have hh := hp.trans hq.symm
      change (datum U).Admits (datum V) (P⁻¹*P,Q⁻¹*Q,Z'⁻¹*Z) at hh
      simpa only [inv_mul_cancel] using hh
    have hu : U = V := by
      apply Subtype.ext
      rw [← pair_range U,← pair_range V,solveRange_eq_iff]
      exact ⟨_,hrel.square_eq,hrel.action_eq⟩
    subst V
    have hZ : Z = Z' := by
      apply LinearEquiv.toLinearMap_injective
      exact solve_values_ext (datum U).full
        (fun w => (hp.square_eq w).trans (hq.square_eq w).symm)
        (fun x w => (hp.action_eq x w).trans (hq.action_eq x w).symm)
    subst Z'
    rfl
  · rintro ⟨P,hP⟩
    obtain ⟨Q,hQ⟩ := (middle_match_iff s D.s P).mp hP
    obtain ⟨U,Z,hZ⟩ := lift_parent s D P Q hQ
    exact ⟨⟨U,⟨(P,Q,Z),hZ⟩⟩,rfl⟩

theorem parent_card (s : Family d e) (D : Datum d e h) [Fintype (Planes s h)] :
    Nat.card (ParentMaps s D.s) = ∑ U : Planes s h, Nat.card (Arrows (datum U) D) := by
  classical
  let : ∀ U : Planes s h, Fintype (Arrows (datum U) D) := fun _ => Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.ofBijective _ (parentMap_bijective s D))]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]

theorem automorphism_card (p : ParentMaps s t) :
    Nat.card (ParentMaps s t) = Nat.card (ParentMaps s s) := by
  apply Nat.card_congr
  exact {
    toFun := fun g => ⟨p.val⁻¹*g.val,by
      rw [movedSpace_mul,g.property]
      exact (congrArg (movedSpace p.val⁻¹) p.property.symm).trans (by
        rw [← movedSpace_mul,inv_mul_cancel,movedSpace_one])⟩
    invFun := fun g => ⟨p.val*g.val,by rw [movedSpace_mul,g.property,p.property]⟩
    left_inv := fun _ => Subtype.ext (mul_inv_cancel_left _ _)
    right_inv := fun _ => Subtype.ext (inv_mul_cancel_left _ _) }

theorem arrows_card {A D : Datum d e h} (p : Arrows A D) :
    Nat.card (Arrows A D) = Nat.card A.stabilizer := by
  apply Nat.card_congr
  exact {
    toFun := fun g => ⟨p.val⁻¹*g.val,g.property.trans p.property.symm⟩
    invFun := fun g => ⟨p.val*g.val,(show A.Admits A g.val from g.property).trans p.property⟩
    left_inv := fun _ => Subtype.ext (mul_inv_cancel_left _ _)
    right_inv := fun _ => Subtype.ext (inv_mul_cancel_left _ _) }

#print axioms parent_card

end Gruppen2048.Binary.Third.Wide
