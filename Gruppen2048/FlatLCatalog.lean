module
public import Gruppen2048.FlatLOrbit
public import Gruppen2048.FlatLInstances

@[expose] public section
namespace Gruppen2048.Flat.L
open Binary
set_option maxHeartbeats 2000000
set_option Elab.async false

/-! Im zweiten Fall sind die zulässigen Markenbilder und ihre Formbahnen
ein vollständiger, getrennter Katalog. -/
namespace Row
open Mask
variable (c : Row)

abbrev Target := Labels 5 2 2
abbrev Entry (l : Target) := ((catalog 5 2 2).entry l).H

noncomputable def label (a : Bits) : Target :=
  ((model_iff).mp (root c (form a)).shape).choose

theorem realizes (a : Bits) : Nonempty (Entry (label c a) ≃* (root c (form a)).M) :=
  ((model_iff).mp (root c (form a)).shape).choose_spec

theorem label_iff {c k : Row} {a b : Bits} :
    label c a = label k b ↔ Nonempty ((root k (form b)).M ≃* (root c (form a)).M) := by
  obtain ⟨f⟩ := realizes c a
  obtain ⟨g⟩ := realizes k b
  rw [← iso_iff]
  constructor
  · rintro ⟨l⟩
    exact ⟨(g.symm.trans l.symm).trans f⟩
  rintro ⟨l⟩
  exact ⟨(f.trans l.symm).trans g.symm⟩

noncomputable def entry : Cell c → Target :=
  Quot.lift (label c) (fun _ _ h => label_iff.mpr (edge_iso c h))

abbrev All := Σ c : Row, Cell c

noncomputable def lookup (x : All) := entry x.1 x.2

theorem injective : Function.Injective lookup := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  induction a using Quot.inductionOn with
  | h a =>
    induction b using Quot.inductionOn with
    | h b =>
      intro h
      obtain ⟨f⟩ := label_iff.mp (show label i a = label j b from h)
      have hi := root_eq f
      subst j
      exact congrArg (Sigma.mk i) (orbit_of_iso i a b f)

theorem surjective : Function.Surjective lookup := by
  intro l
  let e := (catalog 5 2 2).entry l
  obtain ⟨a,⟨f⟩⟩ := represent (d := 4) e.shape
  obtain ⟨c,b,⟨g⟩⟩ := to_root a
  obtain ⟨h⟩ := realizes c b
  refine ⟨⟨c,orbit c b⟩,?_⟩
  change label c b = l
  exact (iso_iff _ _).mp ⟨(h.trans g).trans f⟩

theorem card : Nat.card Target = Nat.card All :=
  (Nat.card_congr (Equiv.ofBijective lookup ⟨injective,surjective⟩)).symm

end Row

end Gruppen2048.Flat.L
