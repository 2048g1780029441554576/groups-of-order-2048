module

public import Gruppen2048.CubicPlaneReps
public import Gruppen2048.CubicIntervalQuot
public import Gruppen2048.CubicIntervalRestrict
public import Gruppen2048.CubicGap

/-! Die Unterräume zwischen I und K werden über den Quotienten K/I
gezählt. Bei der Zählung über injektive Abbildungen reichen deshalb
die Konjugationsklassen in der Dimension e − dim I. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

namespace Interval

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]

omit [Module.Finite F V] in
theorem inside_inj (f : V →ₗ[F] V) (hf : Function.Injective f)
    (K : Submodule F V) (hk : Stable f K) : Function.Injective (inside f K hk) := by
  intro x y he
  exact Subtype.ext (hf (congrArg (fun z : K => z.val) he))

theorem induced_inj (f : V →ₗ[F] V) (hf : Function.Injective f)
    (I : Submodule F V) (hi : Stable f I) : Function.Injective (induced f I hi) := by
  have : Finite V := finite_of_moduleFinite V
  have h := Finite.injective_iff_surjective.mp hf
  have : Finite (V ⧸ I) := Finite.of_surjective I.mkQ I.mkQ_surjective
  apply Finite.injective_iff_surjective.mpr
  intro z
  obtain ⟨x,rfl⟩ := I.mkQ_surjective z
  obtain ⟨a,rfl⟩ := h x
  exact ⟨I.mkQ a,induced_mk f I hi a⟩

abbrev SectionSpace (I K : Submodule F V) := K ⧸ I.comap K.subtype

noncomputable def sectionMap (f : V →ₗ[F] V) (I K : Submodule F V)
    (hi : Stable f I) (hk : Stable f K) : SectionSpace I K →ₗ[F] SectionSpace I K :=
  induced (inside f K hk) (I.comap K.subtype) (inside_stable f I K hi hk)

theorem section_inj (f : V →ₗ[F] V) (hf : Function.Injective f) (I K : Submodule F V)
    (hi : Stable f I) (hk : Stable f K) : Function.Injective (sectionMap f I K hi hk) :=
  induced_inj _ (inside_inj f hf K hk) _ _

theorem section_card (f : V →ₗ[F] V) (I K : Submodule F V) (hi : Stable f I)
    (hk : Stable f K) (h : I ≤ K) (e : ℕ) (he : Module.finrank F I ≤ e) :
    Nat.card (Between f I K e) =
      Nat.card (Planes (sectionMap f I K hi hk) (e - Module.finrank F I)) := by
  have hdim := inside_dim I K h
  rw [restrict_card f I K h hk e,
    quotient_card _ _ (inside_stable f I K hi hk) e (hdim.trans_le he),hdim]
  rfl

end Interval

namespace Intrinsic.Index

open Gruppen2048.Binary.Third.Interval

variable {d e : ℕ} {P : First d} (i : Index P e)

noncomputable def operator := sectionMap (changeCoeffs P 1) (tensorRows i.t)
  (LinearMap.ker i.y) i.lower i.upper

theorem operator_inj : Function.Injective i.operator :=
  section_inj (changeCoeffs P 1) (changeColumnsEquiv P 1).injective _ _ i.lower i.upper

theorem space_count : Nat.card i.Spaces = Nat.card (Planes i.operator i.gap) :=
  section_card _ _ _ i.lower i.upper i.le _ i.small

theorem space_weighted {xs : List (First i.gap × ℕ)} (hx : ClassList xs) :
    Nat.card i.Spaces = monoSum i.operator xs / frames i.gap i.gap :=
  i.space_count.trans (planes_weighted _ i.operator_inj hx)

end Intrinsic.Index

end Gruppen2048.Binary.Third
