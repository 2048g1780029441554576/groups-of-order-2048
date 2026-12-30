module

public import Gruppen2048.PcSpaceDefs

/-!
# Die Rechtsgruppe einer Familie linearer Abbildungen

Zu einer Familie `T` linearer Endomorphismen betrachten wir alle
Basiswechsel, deren Rechtsmultiplikation die Familie nur permutiert.
Enthält die Familie die Identität, so wird jedes Gruppenelement durch ein
Familienmitglied dargestellt. Ist die Familie injektiv und unter
Komposition abgeschlossen, so liegen alle ihre Mitglieder in der Gruppe,
und die Rechtsmultiplikation wird durch Permutationen der Indizes beschrieben.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {I : Type} {d : ℕ}

/-- Die Untergruppe aller Basiswechsel, die durch Rechtsmultiplikation
die Familie `T` permutieren. -/
def rightGroup (T : I → Vec d →ₗ[F] Vec d) : Subgroup (BasisChange d) where
  carrier := {g : BasisChange d |
    ∃ σ : Equiv.Perm I, ∀ i, (T i).comp g.toLinearMap = T (σ i)}
  one_mem' := by
    refine ⟨Equiv.refl I, fun i => ?_⟩
    apply LinearMap.ext
    intro v
    rfl
  mul_mem' := by
    rintro a b ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨σ.trans τ, fun i => ?_⟩
    apply LinearMap.ext
    intro v
    -- Zuerst wirkt `a` auf den Index `i`, danach `b` auf `σ i`.
    have h1 : T i (a (b v)) = T (σ i) (b v) := DFunLike.congr_fun (hσ i) (b v)
    have h2 : T (σ i) (b v) = T (τ (σ i)) v := DFunLike.congr_fun (hτ (σ i)) v
    exact h1.trans h2
  inv_mem' := by
    rintro a ⟨σ, hσ⟩
    refine ⟨σ.symm, fun i => ?_⟩
    apply LinearMap.ext
    intro v
    -- Auswertung der Voraussetzung am Urbild `a.symm v`.
    have h1 : T (σ.symm i) (a (a.symm v)) = T (σ (σ.symm i)) (a.symm v) :=
      DFunLike.congr_fun (hσ (σ.symm i)) (a.symm v)
    rw [a.apply_symm_apply, σ.apply_symm_apply] at h1
    exact h1.symm

/-- Beschreibung der Zugehörigkeit zur Rechtsgruppe. -/
theorem mem_rightGroup {T : I → Vec d →ₗ[F] Vec d} {g : BasisChange d} :
    g ∈ rightGroup T ↔
      ∃ σ : Equiv.Perm I, ∀ i, (T i).comp g.toLinearMap = T (σ i) :=
  Iff.rfl

/-- Enthält die Familie die Identität, so ist jedes Element der Rechtsgruppe
als lineare Abbildung ein Mitglied der Familie. -/
theorem rightGroup_rep (T : I → Vec d →ₗ[F] Vec d) (hid : ∃ i, T i = LinearMap.id)
    (a : rightGroup T) : ∃ i, (a.val).toLinearMap = T i := by
  obtain ⟨i, hi⟩ := hid
  obtain ⟨σ, hσ⟩ := mem_rightGroup.mp a.property
  refine ⟨σ i, ?_⟩
  have h := hσ i
  rw [hi, LinearMap.id_comp] at h
  exact h

/-- Eine injektive, unter Komposition von rechts permutierte Familie lässt sich
in die Rechtsgruppe heben. Die Rechtsmultiplikation mit einem beliebigen
Gruppenelement permutiert die gehobene Familie. -/
theorem rightGroup_table (T : I → Vec d →ₗ[F] Vec d)
    (hi : ∀ i, Function.Injective (T i))
    (hp : ∀ j, ∃ σ : Equiv.Perm I, ∀ i, (T i).comp (T j) = T (σ i)) :
    ∃ t : I → rightGroup T, (∀ i, (t i).val.toLinearMap = T i) ∧
      (∀ a : rightGroup T, ∃ σ : Equiv.Perm I, ∀ i, t i * a = t (σ i)) := by
  -- Auf dem endlichen Raum ist jede injektive Selbstabbildung bijektiv.
  have hb : ∀ i, Function.Bijective (T i) := fun i =>
    Finite.injective_iff_bijective.mp (hi i)
  -- Die zugehörige Äquivalenz hat `T i` als zugrunde liegende Abbildung.
  have he : ∀ i, (LinearEquiv.ofBijective (T i) (hb i)).toLinearMap = T i := by
    intro i
    apply LinearMap.ext
    intro v
    first
      | rfl
      | simp
  -- Die Abgeschlossenheit der Familie liefert die Zugehörigkeit zur Gruppe.
  have hm : ∀ j, LinearEquiv.ofBijective (T j) (hb j) ∈ rightGroup T := by
    intro j
    obtain ⟨σ, hσ⟩ := hp j
    refine mem_rightGroup.mpr ⟨σ, fun i => ?_⟩
    exact (congrArg (fun S : Vec d →ₗ[F] Vec d => (T i).comp S) (he j)).trans (hσ i)
  refine ⟨fun i => ⟨LinearEquiv.ofBijective (T i) (hb i), hm i⟩, he, ?_⟩
  intro a
  obtain ⟨σ, hσ⟩ := mem_rightGroup.mp a.property
  refine ⟨σ, fun i => ?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  -- Vergleich beider Seiten an der Stelle `v`.
  have h1 : LinearEquiv.ofBijective (T i) (hb i) (a.val v) = T i (a.val v) :=
    DFunLike.congr_fun (he i) (a.val v)
  have h2 : T i (a.val v) = T (σ i) v := DFunLike.congr_fun (hσ i) v
  have h3 : LinearEquiv.ofBijective (T (σ i)) (hb (σ i)) v = T (σ i) v :=
    DFunLike.congr_fun (he (σ i)) v
  exact h1.trans (h2.trans h3.symm)

end Gruppen2048.Binary.Space
