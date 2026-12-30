module

public import Gruppen2048.CubicBase
public import Gruppen2048.Coordinates
public import Gruppen2048.FactorModel
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.GroupTheory.Exponent

/-! Ein normierter zentraler Kozykel mit verschwindender Diagonale ist
ein Korand. Die zugehörige Erweiterung hat Exponent höchstens zwei.
Eine lineare Retraktion auf ihren Kern liefert den gesuchten Schnittwechsel. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

open FactorModel

variable {d h : ℕ}

private theorem retract_vec {E : Type} [Group E] (he : ∀ a : E, a ^ 2 = 1)
    (j : V h →* E) (hj : Function.Injective j) :
    ∃ r : E →* V h, ∀ x, r (j x) = x := by
  let : CommGroup E := {
    mul_comm := fun x y =>
      (Commute.of_orderOf_dvd_two (fun g : E => orderOf_dvd_iff_pow_eq_one.mpr (he g)) x y).eq }
  let : Module (ZMod 2) (Additive E) :=
    AddCommGroup.zmodModule (fun y => Additive.toMul.injective (he y.toMul))
  let : Module (ZMod 2) (Additive (V h)) :=
    AddCommGroup.zmodModule (fun y => Additive.toMul.injective (vector_sq y.toMul))
  let f := (MonoidHom.toAdditive j).toZModLinearMap 2
  have hf : Function.Injective f := fun _ _ he => hj he
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨MonoidHom.toAdditive.symm g.toAddMonoidHom,
    fun x => LinearMap.congr_fun hg (Additive.ofMul x)⟩

theorem split_diagonal (c : Cochain d h) (hl : ∀ x, c 0 x = 0)
    (hr : ∀ x, c x 0 = 0) (ha : ∀ x y z, c x y + c (x+y) z = c y z + c x (y+z))
    (hd : ∀ x, c x x = 0) :
    ∃ l : Vec d → Vec h, l 0 = 0 ∧ ∀ x y, c x y + l (x+y) = l x + l y := by
  let f : V d → V d → V h := fun x y => Multiplicative.ofAdd (c x.toAdd y.toAdd)
  have hc : IsNormalizedCocycle f := ⟨fun x => congrArg Multiplicative.ofAdd (hl x.toAdd),
    fun x => congrArg Multiplicative.ofAdd (hr x.toAdd),
    fun x y z => congrArg Multiplicative.ofAdd (ha x.toAdd y.toAdd z.toAdd)⟩
  have he : ∀ g : Model hc, g ^ 2 = 1 := by
    intro g
    have hh : f g.q g.q = 1 := congrArg Multiplicative.ofAdd (hd g.q.toAdd)
    rw [sq]
    refine Model.ext ?_ ?_
    · rw [mul_k,hh,mul_one,← sq,vector_sq,one_k]
    · rw [mul_q,← sq,vector_sq,one_q]
  obtain ⟨r,hj⟩ := retract_vec he (inclusion hc) (inclusion_injective hc)
  refine ⟨fun x => (r (lift hc (Multiplicative.ofAdd x))).toAdd,?_,?_⟩
  · exact congrArg Multiplicative.toAdd (map_one r)
  · intro x y
    have hx := congrArg r (lift_mul_lift hc (Multiplicative.ofAdd x) (Multiplicative.ofAdd y))
    rw [map_mul,map_mul,hj] at hx
    exact congrArg Multiplicative.toAdd hx.symm

end Gruppen2048.Binary.Third
