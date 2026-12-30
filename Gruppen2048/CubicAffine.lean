module

public import Gruppen2048.CubicOrbitCount
public import Gruppen2048.CubicFixed
public import Gruppen2048.CubicSendsAdd

/-! Die Stabilisatorwirkung ist affin. Ihr linearer Anteil ist der
gewöhnliche Transport quadratischer Abbildungen. Die Fixpunkte werden
mit einer expliziten Lösbarkeitsbedingung gezählt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

open Layers Layers.Model

variable {d e h : ℕ}

namespace Datum

variable (A : Datum d e h) (g : A.stabilizer)

theorem point_add (a b : Pair d → Vec h) : A.point (a+b) = A.point a + A.point b := rfl

theorem point_zero : A.point 0 = 0 := rfl

theorem smul_add_point (x : A.space) (a : Pair d → Vec h) :
    g • (x + A.point a) = g • x + A.point (changeColumns g.val.1 g.val.2.2 a) := by
  obtain ⟨b,rfl⟩ := A.point_onto x
  obtain ⟨c,hc⟩ := Admits.sends (show A.Admits A g.val from g.property) b
  rw [← point_add,(A.smul_iff g b c).mpr hc,← point_add]
  exact (A.smul_iff g _ _).mpr (hc.add a)

noncomputable def linearPart : A.space →ₗ[F] A.space where
  toFun x := g • x - g • (0 : A.space)
  map_add' x y := by
    obtain ⟨a,rfl⟩ := A.point_onto y
    have h := A.smul_add_point g 0 a
    rw [zero_add] at h
    rw [A.smul_add_point,h]
    abel
  map_smul' c x := by
    rw [RingHom.id_apply]
    rcases scalar_cases c with rfl | rfl
    · simp only [zero_smul,sub_self]
    · simp only [one_smul]

theorem linearPart_point (a : Pair d → Vec h) :
    A.linearPart g (A.point a) = A.point (changeColumns g.val.1 g.val.2.2 a) := by
  have he := A.smul_add_point g 0 a
  rw [zero_add] at he
  change g • A.point a - g • (0 : A.space) = _
  rw [he,add_sub_cancel_left]

theorem smul_affine (x y : A.space) : g • (x+y) = g • x + A.linearPart g y := by
  obtain ⟨a,rfl⟩ := A.point_onto y
  rw [linearPart_point,smul_add_point]

theorem fixed_iff :
    (∃ x : A.space, g • x = x) ↔
      ∃ x : A.space, x - A.linearPart g x = g • (0 : A.space) :=
  has_fixed_iff (fun x : A.space => g • x) (A.linearPart g) (A.smul_affine g)

open scoped Classical in
theorem fixed_card : Nat.card (MulAction.fixedBy A.space g) =
    if ∃ x : A.space, x - A.linearPart g x = g • (0 : A.space) then
      Nat.card {x : A.space // A.linearPart g x = x} else 0 := by
  by_cases h : ∃ x : A.space, x - A.linearPart g x = g • (0 : A.space)
  · rw [ite_eq_left h]
    obtain ⟨a,ha⟩ := (A.fixed_iff g).mpr h
    change Nat.card {x : A.space // g • x = x} = _
    exact fixed_count_eq (fun x : A.space => g • x) (A.linearPart g) (A.smul_affine g) a ha
  · rw [ite_eq_right h]
    have hn := mt (A.fixed_iff g).mp h
    have : IsEmpty (MulAction.fixedBy A.space g) := ⟨fun x => hn ⟨x.1,x.2⟩⟩
    exact Nat.card_of_isEmpty

end Datum

end Gruppen2048.Binary.Third
