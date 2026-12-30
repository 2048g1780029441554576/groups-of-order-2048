module

public import Gruppen2048.CubicWideBase
public import Gruppen2048.CubicMomentMain

/-! Ordered tensor pairs above a fixed space are the frames counted
by the second moment. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Moment Gruppen2048.Binary.Third.Interval

variable {d e h : ℕ}

theorem dual_frames (V : Type) [AddCommGroup V] [Module F V] [Module.Finite F V] (h : ℕ) :
    Nat.card {X : LastDual h →ₗ[F] V // Function.Injective X} =
      frames (Module.finrank F V) h := by
  have hd : Module.finrank F (LastDual h) = h := by
    unfold LastDual
    rw [Subspace.dual_finrank_eq,finrank_vec_frames]
  by_cases hh : h ≤ Module.finrank F V
  · let b : Vec h ≃ₗ[F] LastDual h := LinearEquiv.ofFinrankEq _ _
      ((finrank_vec_frames _).trans hd.symm)
    rw [← Interval.based_id_card (V := V) h hh]
    refine Nat.card_congr {
      toFun := fun X => ⟨X.val.comp b.toLinearMap,X.property.comp b.injective,Interval.stable_id _⟩
      invFun := fun Y => ⟨Y.val.comp b.symm.toLinearMap,Y.property.1.comp b.symm.injective⟩
      left_inv := fun X => Subtype.ext (LinearMap.ext fun x => congrArg X.val (b.apply_symm_apply x))
      right_inv := fun Y => Subtype.ext (LinearMap.ext fun x => congrArg Y.val (b.symm_apply_apply x)) }
  · have : IsEmpty {X : LastDual h →ₗ[F] V // Function.Injective X} :=
      ⟨fun X => hh (hd ▸ LinearMap.finrank_le_finrank_of_injective X.property)⟩
    rw [Nat.card_of_isEmpty,frames_zero (Nat.lt_of_not_le hh)]

abbrev FibreE (s : Family d e) (h : ℕ) := {a : Base d e h // a.E = middleSpace s}

def embedE (s : Family d e) (h : ℕ)
    (X : {X : LastDual h →ₗ[F] solveSpace s // Function.Injective X}) : FibreE s h :=
  ⟨⟨(tensorMap s).comp ((solveSpace s).subtype.comp X.val),middleSpace s,middle_finrank s,
    fun _ => tensor_inside _ _ _,fun f => (tensor_law_iff _ _ _).mpr (X.val f).property,
    (tensorMap_injective s).comp (Subtype.val_injective.comp X.property)⟩,rfl⟩

theorem embedE_bijective (s : Family d e) (h : ℕ) : Function.Bijective (embedE s h) := by
  constructor
  · intro X Y he
    exact Subtype.ext (LinearMap.ext fun f => Subtype.ext (tensorMap_injective s
      (congrArg (fun a : FibreE s h => a.val.t f) he)))
  · intro a
    have hex (f : LastDual h) : ∃ p : solveSpace s, tensorMap s p.val = a.val.t f := by
      obtain ⟨S,B,hp⟩ := tensor_factor s _ (a.property ▸ a.val.inside f)
      exact ⟨⟨(S,B),(tensor_law_iff _ _ _).mp (hp ▸ a.val.law f)⟩,hp.symm⟩
    choose p hp using hex
    let X : LastDual h →ₗ[F] solveSpace s := {
      toFun := p
      map_add' := fun f g => Subtype.ext (tensorMap_injective s (by
        change tensorMap s (p (f+g)).val = tensorMap s ((p f).val + (p g).val)
        rw [hp,map_add,map_add,hp,hp]))
      map_smul' := fun c f => Subtype.ext (tensorMap_injective s (by
        change tensorMap s (p (c • f)).val = tensorMap s (c • (p f).val)
        rw [hp,map_smul,map_smul,hp])) }
    have hi : Function.Injective X := by
      intro f g hfg
      exact a.val.inj ((hp f).symm.trans ((congrArg (fun z : solveSpace s =>
        tensorMap s z.val) hfg).trans (hp g)))
    exact ⟨⟨X,hi⟩,Subtype.ext (Base.ext (LinearMap.ext hp) a.property.symm)⟩

theorem base_mass (d e h : ℕ) :
    Nat.card (Base d e h) = ∑ᶠ E : Middle d e, frames (dimT E.val) h := by
  classical
  let : Fintype (Middle d e) := Fintype.ofFinite _
  let : Fintype (Base d e h) := Fintype.ofFinite _
  let f (a : Base d e h) : Middle d e := ⟨a.E,a.dim⟩
  rw [finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card,← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun E _ => ?_
  obtain ⟨s,hs⟩ := middle_all E.val E.property
  let : AddCommGroup (solveSpace s) :=
    @Submodule.addCommGroup F (Scalars d e) _ Prod.instAddCommGroup _ (solveSpace s)
  rw [← hs,dimT_middle,← dual_frames, Nat.card_congr (Equiv.ofBijective _ (embedE_bijective s h)),
    Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,hs]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem pair_mass (d e : ℕ) :
    Nat.card (Base d e 2) = ∑ᶠ E : Middle d e, pairWeight (dimT E.val) := by
  have hw (n : ℕ) : frames n 2 = pairWeight n := by
    rw [← framesCalc_eq]
    simp [framesCalc,pairWeight]
  simp only [base_mass,hw]

#print axioms pair_mass

end Gruppen2048.Binary.Third.Wide
