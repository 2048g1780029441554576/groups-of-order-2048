module

public import Gruppen2048.CubicExtension
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Eine Retraktion auf den innersten Kern einer dreistufigen Erweiterung.
Der abelsche Kern `M` darf Elemente der Ordnung vier enthalten. Auf der
Untergruppe der Elemente mit verschwindendem Doppelten ist die Retraktion
additiv, außerhalb davon wird sie durch null fortgesetzt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

/-- Eine injektive additive Abbildung zwischen abelschen Gruppen, in denen
jedes Doppelte verschwindet, besitzt eine additive Retraktion. Beide Gruppen
sind abstrakt, damit die Modulstrukturen über `ZMod 2` eindeutig bleiben. -/
theorem exists_retract_of_double_zero {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (hX : ∀ x : X, x + x = 0) (hY : ∀ y : Y, y + y = 0)
    (j : Y →+ X) (hj : Function.Injective j) :
    ∃ r : X →+ Y, ∀ y, r (j y) = y := by
  let : Module (ZMod 2) X :=
    AddCommGroup.zmodModule (n := 2) (fun x => (two_nsmul x).trans (hX x))
  let : Module (ZMod 2) Y :=
    AddCommGroup.zmodModule (n := 2) (fun y => (two_nsmul y).trans (hY y))
  let f := j.toZModLinearMap 2
  have hf : Function.Injective f := fun _ _ hxy => hj hxy
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨g.toAddMonoidHom, fun y => LinearMap.congr_fun hg y⟩

/-- Elemente mit verschwindendem Doppelten sind unter Addition abgeschlossen. -/
theorem double_add_zero {X : Type} [AddCommGroup X] {a b : X}
    (ha : a + a = 0) (hb : b + b = 0) : a + b + (a + b) = 0 := by
  rw [add_add_add_comm, ha, hb, add_zero]

/-- Die Untergruppe aller Elemente mit verschwindendem Doppelten. -/
def doubleKernel (X : Type) [AddCommGroup X] : AddSubgroup X where
  carrier := {a | a + a = 0}
  zero_mem' := by
    change (0 : X) + 0 = 0
    exact add_zero 0
  add_mem' := by
    intro a b ha hb
    change a + a = 0 at ha
    change b + b = 0 at hb
    change a + b + (a + b) = 0
    exact double_add_zero ha hb
  neg_mem' := by
    intro a ha
    change a + a = 0 at ha
    change -a + -a = 0
    rw [← neg_add, ha, neg_zero]

theorem mem_doubleKernel {X : Type} [AddCommGroup X] (a : X) :
    a ∈ doubleKernel X ↔ a + a = 0 := Iff.rfl

/-- In der Untergruppe selbst verschwindet jedes Doppelte. -/
theorem doubleKernel_double {X : Type} [AddCommGroup X] (a : doubleKernel X) :
    a + a = 0 := by
  apply Subtype.ext
  exact (mem_doubleKernel a.val).mp a.property

variable {M : Type} [AddCommGroup M] {e h : ℕ}

/-- Die Einbettung des innersten Kerns landet in der Untergruppe der
Elemente mit verschwindendem Doppelten. -/
def incDouble (L : Layers M e h) : Vec h →+ doubleKernel M where
  toFun z := ⟨L.inc z, (mem_doubleKernel _).mpr (L.inc_twice z)⟩
  map_zero' := by
    apply Subtype.ext
    exact map_zero L.inc
  map_add' := by
    intro a b
    apply Subtype.ext
    exact map_add L.inc a b

theorem incDouble_injective (L : Layers M e h) : Function.Injective L.incDouble := by
  intro a b hab
  apply L.inj
  exact congrArg Subtype.val hab

/-- Es gibt eine normierte Abbildung auf den innersten Kern, die dort die
Identität ist und auf Elementen mit verschwindendem Doppelten additiv ist. -/
theorem two_retract (L : Layers M e h) :
    ∃ k : M → Vec h, k 0 = 0 ∧ (∀ z, k (L.inc z) = z) ∧
      (∀ a b, a + a = 0 → b + b = 0 → k (a + b) = k a + k b) := by
  classical
  obtain ⟨r, hr⟩ := exists_retract_of_double_zero
    (doubleKernel_double (X := M)) (fun y : Vec h => twice y)
    L.incDouble L.incDouble_injective
  -- Außerhalb der Untergruppe wird die Retraktion durch null fortgesetzt.
  obtain ⟨k, hk⟩ : ∃ k : M → Vec h, ∀ (a : M) (ha : a + a = 0),
      k a = r ⟨a, (mem_doubleKernel a).mpr ha⟩ :=
    ⟨fun a => if ha : a + a = 0 then r ⟨a, (mem_doubleKernel a).mpr ha⟩ else 0,
      fun _ ha => dite_eq_left ha⟩
  have hinc : ∀ z, k (L.inc z) = z := fun z =>
    (hk (L.inc z) (L.inc_twice z)).trans (hr z)
  refine ⟨k, ?_, hinc, ?_⟩
  · -- Die Normierung folgt aus der Retraktionseigenschaft bei null.
    have h0 := hinc 0
    rwa [map_zero L.inc] at h0
  · intro a b ha hb
    rw [hk (a + b) (double_add_zero ha hb), hk a ha, hk b hb]
    exact map_add r ⟨a, (mem_doubleKernel a).mpr ha⟩ ⟨b, (mem_doubleKernel b).mpr hb⟩

end Gruppen2048.Binary.Third.Layers
