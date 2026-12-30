module

public import Gruppen2048.PcFrameSame
public import Gruppen2048.PcSpaceSubgroup

/-!
# Wege von Zügen als Elemente der Rechtsgruppe

Jeder Zug der markierten Elterngruppe wirkt durch eine injektive lineare
Abbildung auf die Vektoren und permutiert dabei die Familie `A`. Auf dem
endlichen Raum ist eine solche Abbildung ein Basiswechsel und liegt daher in
der Rechtsgruppe von `A`. Entlang eines Weges von Zügen entsteht so ein
einziges Gruppenelement, das alle Masken zugleich mitführt.

Außerdem zeigen wir, dass ein Basiswechsel, der einen Unterraum in einen
Unterraum gleichen Rangs abbildet, diesen bereits genau trifft.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Eine injektive lineare Abbildung, deren Rechtsmultiplikation die Familie
`A` permutiert, wird durch ein Element der Rechtsgruppe dargestellt. -/
theorem rightGroup_of_injective {d : ℕ} {I : Type} {A : I → Vec d →ₗ[F] Vec d}
    {U : Vec d →ₗ[F] Vec d} (hi : Function.Injective U)
    (hp : ∃ σ : Equiv.Perm I, ∀ i, (A i).comp U = A (σ i)) :
    ∃ u : Space.rightGroup A, ∀ x : Vec d, u.val x = U x := by
  -- Auf dem endlichen Raum ist `U` bijektiv.
  have hb : Function.Bijective U := Finite.injective_iff_bijective.mp hi
  -- Die zugehörige Äquivalenz hat `U` als zugrunde liegende Abbildung.
  have he : (LinearEquiv.ofBijective U hb).toLinearMap = U := by
    apply LinearMap.ext
    intro v
    first
      | rfl
      | simp
  obtain ⟨σ,hσ⟩ := hp
  have hm : LinearEquiv.ofBijective U hb ∈ Space.rightGroup A := by
    refine Space.mem_rightGroup.mpr ⟨σ,fun i => ?_⟩
    exact (congrArg (fun S : Vec d →ₗ[F] Vec d => (A i).comp S) he).trans (hσ i)
  exact ⟨⟨LinearEquiv.ofBijective U hb,hm⟩,fun x => DFunLike.congr_fun he x⟩

/-- Entlang erreichbarer Präsentationen gibt es ein einziges Element der
Rechtsgruppe, das die Masken aller Vektoren zugleich mitführt. -/
theorem CompleteSteps.walk_space {d : ℕ} {I : Type} {rs : Code} {bs : List ℕ}
    {gs : Mark.Moves} {A : I → Vec d →ₗ[F] Vec d}
    (hs : CompleteSteps rs bs gs A) {H : Type} [Group H] {xs ys : List H}
    (hy : Mark.Reach gs xs ys) (hp : Presents rs xs) :
    ∃ a : Space.rightGroup A, Presents rs ys ∧ ∀ x : Vec d,
      LineChange rs xs ys (encode bs x) (encode bs (a.val x)) := by
  induction hy with
  | refl =>
    -- Der leere Weg gehört zum neutralen Element.
    refine ⟨1,hp,fun x => ?_⟩
    have hx : (1 : Space.rightGroup A).val x = x := rfl
    rw [hx]
    intro G _ φ hl
    exact hl
  | @step zs g _ hg ih =>
    obtain ⟨a,hz,hline⟩ := ih
    obtain ⟨U,hU,hσ⟩ := hs g hg
    obtain ⟨u,hu⟩ := rightGroup_of_injective hU.1 hσ
    -- Zuerst wirkt der bisherige Weg `a`, danach der neue Zug `u`.
    refine ⟨u * a,(hU.2 hz).1,fun x => ?_⟩
    have hx : (u * a).val x = U (a.val x) := hu (a.val x)
    rw [hx]
    intro G _ φ hl
    exact (hU.2 hz).2 (a.val x) (hline x hl)

/-- Bildet ein Basiswechsel den Unterraum `U` in einen Unterraum `W` gleichen
Rangs ab, so ist `U` genau das Urbild von `W`. -/
theorem space_image_iff {d : ℕ} {U W : Space.Plane d} (a : BasisChange d)
    (hr : Space.rankOf U = Space.rankOf W) (h : ∀ x ∈ U, a x ∈ W) :
    ∀ x, x ∈ U ↔ a x ∈ W := by
  -- Das Bild von `U` liegt in `W`.
  have hle : Submodule.map a.toLinearMap U ≤ W := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := Submodule.mem_map.mp hy
    rw [← hxy]
    exact h x hx
  -- Ein Basiswechsel erhält den Rang.
  have hrank : Module.finrank F (Submodule.map a.toLinearMap U) = Module.finrank F U := by
    exact LinearEquiv.finrank_map_eq a U
  -- Wegen gleicher Ränge stimmen Bild und Ziel überein.
  have hmap : Submodule.map a.toLinearMap U = W :=
    Submodule.eq_of_le_of_finrank_le hle (le_of_eq (hr.symm.trans hrank.symm))
  intro x
  refine ⟨h x,fun hx => ?_⟩
  have hx' : a x ∈ Submodule.map a.toLinearMap U := by
    rw [hmap]
    exact hx
  obtain ⟨y,hy,hxy⟩ := Submodule.mem_map.mp hx'
  -- Die Injektivität identifiziert das Urbild mit `x`.
  have e : y = x := a.injective hxy
  rw [← e]
  exact hy

end Gruppen2048.PC.Plane
