module

public import Gruppen2048.CubicNatural

/-! Die duale Fixpunktzählung für eine letzte Schicht der Dimension eins.
Die Funktionale auf den Koeffizienten müssen sämtliche Verschiebungen
annullieren und unter dem gegebenen Basiswechsel fest bleiben. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

open Layers Layers.Model

variable {d e h : ℕ}

theorem fixed_dual_card {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (R : V →ₗ[F] V) :
    2 ^ Module.finrank F (LinearMap.ker (LinearMap.id - R)) =
      Nat.card {y : Module.Dual F V // ∀ x, y (R x) = y x} := by
  let f : V →ₗ[F] V := LinearMap.id - R
  let W := LinearMap.range f
  have he (y : Module.Dual F V) : y ∈ W.dualAnnihilator ↔ ∀ x, y (R x) = y x := by
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro hy x
      have hh : y (x - R x) = 0 := hy _ (LinearMap.mem_range_self f x)
      rw [map_sub,sub_eq_zero] at hh
      exact hh.symm
    · rintro hy _ ⟨x,rfl⟩
      change y (x - R x) = 0
      rw [map_sub,hy,sub_self]
  let i : W.dualAnnihilator ≃ {y : Module.Dual F V // ∀ x, y (R x) = y x} :=
    Equiv.subtypeEquivRight he
  have hd : Module.finrank F (LinearMap.ker f) = Module.finrank F W.dualAnnihilator :=
    Nat.add_left_cancel (f.finrank_range_add_finrank_ker.trans
      (Subspace.finrank_add_finrank_dualAnnihilator_eq W).symm)
  rw [← Nat.card_congr i,Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod,← hd]

namespace Datum

variable (A : Datum d e 1) (g : A.stabilizer)

def DualFixed (y : Module.Dual F (Pair d → Vec 1)) : Prop :=
  (∀ U T, y (motionMap A.s A.S A.B (U,T)) = 0) ∧
  ∀ a, y (changeColumns g.val.1 g.val.2.2 a) = y a

theorem fixed_dual :
    Nat.card (MulAction.fixedBy A.space g) =
      Nat.card {y : Module.Dual F (Pair d → Vec 1) // A.DualFixed g y} := by
  rw [A.fixed_pow_one]
  let W := LinearMap.range (motionMap A.s A.S A.B)
  let E : Module.Dual F A.space ≃ₗ[F] W.dualAnnihilator := W.dualQuotEquivDualAnnihilator
  have he : 2 ^ Module.finrank F (LinearMap.ker (A.equation g)) =
      Nat.card {y : Module.Dual F A.space // ∀ x, y (A.linearPart g x) = y x} :=
    fixed_dual_card (A.linearPart g)
  rw [he]
  have hall (y : Module.Dual F (Pair d → Vec 1)) :
      y ∈ W.dualAnnihilator ↔ ∀ U T, y (motionMap A.s A.S A.B (U,T)) = 0 := by
    rw [Submodule.mem_dualAnnihilator]
    exact ⟨fun hy U T => hy _ (LinearMap.mem_range_self _ (U,T)),
      fun hy _ ⟨⟨U,T⟩,h⟩ => h ▸ hy U T⟩
  let f : {y : Module.Dual F A.space // ∀ x, y (A.linearPart g x) = y x} →
      {y : Module.Dual F (Pair d → Vec 1) // A.DualFixed g y} := fun y =>
    ⟨(E y.val).val,(hall _).mp (E y.val).property,fun a => by
      have hh := y.property (A.point a)
      rw [A.linearPart_point] at hh
      exact hh⟩
  have hi : Function.Injective f := by
    intro x y he
    have he' := congrArg Subtype.val he
    exact Subtype.ext (E.injective (Subtype.ext he'))
  have hs : Function.Surjective f := by
    rintro ⟨y,hy,hg⟩
    obtain ⟨z,hz⟩ := E.surjective ⟨y,(hall _).mpr hy⟩
    have hz' (a : Pair d → Vec 1) : z (A.point a) = y a := by
      exact DFunLike.congr_fun (congrArg Subtype.val hz) a
    have hv := congrArg Subtype.val hz
    refine ⟨⟨z,?_⟩,Subtype.ext hv⟩
    intro x
    obtain ⟨a,rfl⟩ := A.point_onto x
    rw [A.linearPart_point,hz',hz',hg]
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)

end Datum

end Gruppen2048.Binary.Third
