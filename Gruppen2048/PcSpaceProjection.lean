module

public import Gruppen2048.PcSpaceDefs

/-!
# Unterräume über dem Kern einer Projektion

Bei einer äquivarianten Projektion entsprechen die Bahnen von Unterräumen,
die den Kern enthalten, genau den Bahnen ihrer Bilder im Zielraum.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {A : Type} [Group A] {d e : ℕ}

theorem rank_image (π : Vec d →ₗ[F] Vec e) (U : Plane d) (hu : π.ker ≤ U) :
    rankOf (U.map π) + rankOf π.ker = rankOf U := by
  let f := π.comp U.subtype
  have hr : f.range = U.map π := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
  let g : f.ker →ₗ[F] π.ker := {
    toFun := fun x => ⟨x.val.val,x.property⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hb : Function.Bijective g := by
    constructor
    · intro x y he
      exact Subtype.ext (Subtype.ext (congrArg (fun z : π.ker => z.val) he))
    · intro x
      exact ⟨⟨⟨x.val,hu x.property⟩,x.property⟩,rfl⟩
  have h := f.finrank_range_add_finrank_ker
  rw [hr,(LinearEquiv.ofBijective g hb).finrank_eq] at h
  exact h

theorem containing_kernel (ρ : A →* BasisChange d) (σ : A →* BasisChange e)
    (π : Vec d →ₗ[F] Vec e) (hs : Function.Surjective π)
    (he : ∀ a v, π (ρ a v) = σ a (π v)) (k : ℕ) :
    number ρ (fun U => rankOf U = k + rankOf π.ker ∧ π.ker ≤ U) =
      number σ (fun W => rankOf W = k) := by
  let P := fun U => rankOf U = k + rankOf π.ker ∧ π.ker ≤ U
  let Q : Plane e → Prop := fun W => rankOf W = k
  let pull : {W : Plane e // Q W} → {U : Plane d // P U} := fun W =>
    ⟨W.val.comap π,by
      have hh := rank_image π (W.val.comap π) (LinearMap.ker_le_comap π)
      rw [Submodule.map_comap_eq_of_surjective hs,show rankOf W.val = k from W.property] at hh
      exact ⟨hh.symm,LinearMap.ker_le_comap π⟩⟩
  have rel (X Y : {W : Plane e // Q W}) :
      imageRel σ Q X Y ↔ imageRel ρ P (pull X) (pull Y) := by
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨a,fun v => ?_⟩
      change π v ∈ X.val ↔ π (ρ a v) ∈ Y.val
      rw [he]
      exact ha _
    · rintro ⟨a,ha⟩
      refine ⟨a,fun w => ?_⟩
      obtain ⟨v,rfl⟩ := hs w
      rw [← he]
      exact ha v
  let b : Spaces σ Q → Spaces ρ P :=
    Quotient.lift (fun W => Quotient.mk _ (pull W))
      (fun X Y h => Quotient.sound ((rel X Y).mp h))
  have hb : Function.Bijective b := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro X Y hb'
      exact Quotient.sound ((rel X Y).mpr (Quotient.exact hb'))
    · intro x
      refine Quotient.inductionOn x ?_
      intro U
      have hm : rankOf (U.val.map π) = k :=
        Nat.add_right_cancel ((rank_image π U.val U.property.2).trans U.property.1)
      let W : {W : Plane e // Q W} := ⟨U.val.map π,hm⟩
      have hw : pull W = U := by
        apply Subtype.ext
        exact (Submodule.comap_map_eq π U.val).trans (sup_eq_left.mpr U.property.2)
      exact ⟨Quotient.mk _ W,congrArg (Quotient.mk _) hw⟩
  exact (Nat.card_congr (Equiv.ofBijective b hb)).symm

end Gruppen2048.Binary.Space
