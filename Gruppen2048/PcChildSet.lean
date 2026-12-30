module

public import Gruppen2048.PcVectorStage
public import Gruppen2048.PcLabelMap
public import Gruppen2048.PcBase22Parent

/-!
# Isomorphietypen über einer festen Elterngruppe

Die Kinder eines Codes `rs` sind die Isomorphietypen mit dem um eine Eins
verlängerten Profil, die durch irgendeinen Lift von `rs` beschrieben werden.
Eine Markierung der zulässigen Masken bildet surjektiv auf diese Typen ab.
Zwei Marken haben genau dann dasselbe Bild, wenn eine gemeinsame Gruppe
beide zugehörigen Codes trägt.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Die Isomorphietypen mit Profil `p ++ [1]`, die durch einen Lift des
Codes `rs` beschrieben werden. Die Maske `b` muss dabei nicht zulässig sein. -/
def childSet (p : List ℕ) (rs : Code) : Set {t : T // profile t = p ++ [1]} :=
  {z | ∃ (a : Law 2048) (b : ℕ), isoType a = z.val ∧ HasCode (Carrier a) (liftCode rs b)}

/-- Die Zugehörigkeit zur Kindermenge in ausgeschriebener Form. -/
theorem mem_childSet {p : List ℕ} {rs : Code} {z : {t : T // profile t = p ++ [1]}} :
    z ∈ childSet p rs ↔ ∃ (a : Law 2048) (b : ℕ),
      isoType a = z.val ∧ HasCode (Carrier a) (liftCode rs b) :=
  Iff.rfl

/-- Durchlaufen die Masken `xmask x` genau die zulässigen Masken von `rs`, so
gibt es eine surjektive Abbildung von den Marken auf die Kindermenge. Zwei
Marken haben genau dann dasselbe Bild, wenn eine endliche Gruppe mit dem
verlängerten Profil beide Codes trägt. -/
theorem child_surjection {X : Type} {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code}
    (hp : ∀ a ∈ p ++ [1], 0 < a) (ht : (p ++ [1]).sum = 11)
    (hr : Ready p t rs) (hs : ∃ (H : Type) (_ : Group H), HasShape H p ∧ HasCode H rs)
    (xmask : X → ℕ) (hx : ∀ x, xmask x ∈ viable rs t)
    (hc : ∀ a ∈ viable rs t, ∃ x, xmask x = a) :
    ∃ f : X → ↥(childSet p rs), Function.Surjective f ∧
      ∀ x y, f x = f y ↔ ∃ (G : Type) (_ : Group G) (_ : Finite G),
        HasShape G (p ++ [1]) ∧ HasCode G (liftCode rs (xmask x)) ∧
          HasCode G (liftCode rs (xmask y)) := by
  -- Jede Marke wird durch eine Gruppentafel aus der Kindermenge vertreten.
  have key : ∀ x : X, ∃ z : ↥(childSet p rs), ∃ a : Law 2048,
      isoType a = z.val.val ∧ HasCode (Carrier a) (liftCode rs (xmask x)) ∧
        HasShape (Carrier a) (p ++ [1]) := by
    intro x
    obtain ⟨_, G, hG, xs, y, hq, hshape, _⟩ := viable_output_sound hr (hx x)
    have hcode : HasCode G (liftCode rs (xmask x)) := ⟨xs ++ [y], hq⟩
    have hcard : Nat.card G = 2048 := by
      have h := shape_card hshape
      rw [ht] at h
      exact h.trans rfl
    have hfin : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨a, ⟨e⟩⟩ := represented G hcard
    have hshape' : HasShape (Carrier a) (p ++ [1]) := shape_of_iso e.symm hshape
    have hcode' : HasCode (Carrier a) (liftCode rs (xmask x)) := HasCode.iso hcode e.symm
    have hprof : profile (isoType a) = p ++ [1] :=
      (shape_iff_profile a (p ++ [1]) hp).mp hshape'
    have hmem : (⟨isoType a, hprof⟩ : {t : T // profile t = p ++ [1]}) ∈ childSet p rs :=
      mem_childSet.mpr ⟨a, xmask x, rfl, hcode'⟩
    exact ⟨⟨⟨isoType a, hprof⟩, hmem⟩, a, rfl, hcode', hshape'⟩
  choose f a ha hf hg using key
  refine ⟨f, ?_, ?_⟩
  · -- Surjektivität: Der Elternquotient eines Vertreters trägt den Code `rs`,
    -- also beschreibt auch eine zulässige Maske diesen Vertreter.
    intro z
    obtain ⟨b, m, hb, hcode⟩ := mem_childSet.mp z.property
    have hprof : profile (isoType b) = p ++ [1] :=
      (congrArg profile hb).trans z.val.property
    have hshape : HasShape (Carrier b) (p ++ [1]) :=
      (shape_iff_profile b (p ++ [1]) hp).mpr hprof
    obtain ⟨H, hH, hHs, hHc⟩ := hs
    have hpar := HasCode.parent_unique hshape hr.1 hHs hHc hcode
    obtain ⟨m', hm', hcode'⟩ := viable_output_cover hr hshape hpar
    obtain ⟨x, rfl⟩ := hc m' hm'
    have h1 : isoType (a x) = isoType b :=
      (isoType_eq_iff _ _).mpr (HasCode.equiv (hf x) hcode')
    exact ⟨x, Subtype.ext (Subtype.ext ((ha x).symm.trans (h1.trans hb)))⟩
  · intro x y
    constructor
    · -- Gleiche Bilder: Der Vertreter von `y` trägt auch den Code zu `x`.
      intro h
      have h0 : (f x).val.val = (f y).val.val := by rw [h]
      have h1 : isoType (a x) = isoType (a y) :=
        (ha x).trans (h0.trans (ha y).symm)
      obtain ⟨e⟩ := (isoType_eq_iff _ _).mp h1
      have h2 : HasCode (Carrier (a y)) (liftCode rs (xmask x)) := HasCode.iso (hf x) e
      exact ⟨Carrier (a y), inferInstance, inferInstance, hg y, h2, hf y⟩
    · -- Eine gemeinsame Gruppe verbindet die beiden Vertreter.
      rintro ⟨G, hG, _, _, hcx, hcy⟩
      obtain ⟨e1⟩ := HasCode.equiv (hf x) hcx
      obtain ⟨e2⟩ := HasCode.equiv hcy (hf y)
      have h1 : isoType (a x) = isoType (a y) :=
        (isoType_eq_iff _ _).mpr ⟨e1.trans e2⟩
      exact Subtype.ext (Subtype.ext ((ha x).symm.trans (h1.trans (ha y))))

end Gruppen2048.PC.Plane
