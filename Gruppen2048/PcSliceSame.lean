module

public import Gruppen2048.PcFrameMove
public import Gruppen2048.PcMarkStage
public import Gruppen2048.PcMarkProject

/-!
# Invarianz von Schnittdaten unter Isomorphie

Eine Familie linearer Abbildungen `A i` auf den Koordinaten der Masken werde
von jedem Zug nur permutiert. Beschreiben zwei zulässige Masken dieselbe
Gruppe, so stimmen die Werte der Familie auf ihnen bis auf eine Permutation
der Indizes überein.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Jeder Zug aus `gs` wirkt linear auf den Masken, erhält den Bereich `W` und
permutiert die Familie `A`. -/
def SliceSteps {d : ℕ} {I : Type} (rs : Code) (bs : List ℕ) (gs : Mark.Moves)
    (A : I → Vec d →ₗ[F] Vec d) (W : Vec d → Prop) : Prop :=
  ∀ g ∈ gs, ∃ U : Vec d →ₗ[F] Vec d, Step rs bs g U ∧ (∀ x, W x → W (U x)) ∧
    ∃ σ : Equiv.Perm I, ∀ i, (A i).comp U = A (σ i)

/-- Entlang einer Kette von Zügen bleibt die Präsentation erhalten. Die Maske
`x` geht in eine Maske `z` aus `W` über, auf der die Familie `A` bis auf eine
Permutation dieselben Werte annimmt. -/
theorem SliceSteps.reach {d : ℕ} {I : Type} {bs : List ℕ} {rs : Code} {gs : Mark.Moves}
    {A : I → Vec d →ₗ[F] Vec d} {W : Vec d → Prop}
    (hs : SliceSteps rs bs gs A W) {H : Type} [Group H] {xs ys : List H}
    (h : Mark.Reach gs xs ys) (hp : Presents rs xs) {x : Vec d} (hx : W x) :
    Presents rs ys ∧ ∃ z : Vec d, W z ∧
      LineChange rs xs ys (encode bs x) (encode bs z) ∧
        ∃ σ : Equiv.Perm I, ∀ i, A i z = A (σ i) x := by
  induction h with
  | refl =>
    exact ⟨hp, x, hx, LineChange.refl rs xs (encode bs x), Equiv.refl I, fun _ => rfl⟩
  | @step vs a _ ha ih =>
    obtain ⟨hq, z, hz, hl, σ, hσ⟩ := ih
    obtain ⟨U, hU, hW, τ, hτ⟩ := hs a ha
    obtain ⟨hq', hl'⟩ := hU.2 hq
    refine ⟨hq', U z, hW z hz, hl.trans (hl' z), Equiv.trans τ σ, fun i => ?_⟩
    -- Der neue Zug permutiert die Familie durch `τ`, die bisherige Kette durch `σ`.
    have h1 := DFunLike.congr_fun (hτ i) z
    rw [LinearMap.comp_apply] at h1
    exact h1.trans (hσ (τ i))

/-- Beschreiben zwei Masken aus `W` dieselbe Gruppe, so stimmen die Werte der
Familie `A` auf ihnen bis auf eine Permutation der Indizes überein. -/
theorem SliceSteps.same {d : ℕ} {I : Type} {p bs : List ℕ} {rs : Code} {gs : Mark.Moves}
    {A : I → Vec d →ₗ[F] Vec d} {W : Vec d → Prop} {t : Code → ℕ → Bool}
    (hs : SliceSteps rs bs gs A W) (hm : Mark.Marked p rs gs) (hr : Ready p t rs)
    (hpos : 0 < p.length) (hinj : Function.Injective (encode (d := d) bs))
    (hv : ∀ x, W x → encode bs x ∈ viable rs t)
    {G : Type} [Group G] [Finite G] {x y : Vec d} (hx : W x) (hy : W y)
    (hg : HasShape G (p ++ [1])) (ha : HasCode G (liftCode rs (encode bs x)))
    (hb : HasCode G (liftCode rs (encode bs y))) :
    ∃ σ : Equiv.Perm I, ∀ i, A i x = A (σ i) y := by
  obtain ⟨H, iH, hh, hc⟩ := hm.sound
  obtain ⟨xs, hp⟩ := hc
  obtain ⟨vs, z, hvs⟩ := split_lift ha
  obtain ⟨us, u, hus⟩ := split_lift hb
  -- Die erste Präsentation liefert die gemeinsame Projektion `π`.
  obtain ⟨π, hπ, hmap, hz, _, hk⟩ := hp.project hvs hr.1 (liftCode_ok rs (encode bs x))
  -- Auch die zweite Präsentation wird durch `π` auf eine Präsentation von `H` abgebildet.
  obtain ⟨huz, hq⟩ := hp.project_mark hus hr.1 hg hh π hπ hz hk
  have hz1 : π z = 1 := (hk z).mpr (Or.inr rfl)
  have hu1 : π u = 1 := (hk u).mpr (Or.inr huz)
  have hl : LineChange rs xs (us.map π) (encode bs x) (encode bs y) :=
    line_change_of_model π hvs hmap hz1 hus rfl hu1
  -- Die Züge verbinden beide Präsentationen von `H`.
  obtain ⟨_, w, hw, hlw, σ, hσ⟩ := hs.reach (hm.full hp hq) hp hx
  -- Die Zielmaske ist eindeutig bestimmt.
  have he : encode bs w = encode bs y :=
    line_change_unique hp hq hh hpos hr (hv x hx) (hv w hw) (hv y hy) hlw hl
  have hwy : w = y := hinj he
  refine ⟨σ.symm, fun i => ?_⟩
  have h1 := hσ (σ.symm i)
  rw [Equiv.apply_symm_apply, hwy] at h1
  exact h1.symm

end Gruppen2048.PC.Plane
