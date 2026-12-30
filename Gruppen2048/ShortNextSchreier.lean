module
public import Gruppen2048.FifthFiber
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! Eine Schreierstufe für den Markenabstieg ohne Auflösbarkeitsannahme.
Man prüft nur positive Erzeugerkanten und darf bereits reduzierte
Stabilisatorerzeuger liefern. Auch die Umgebungsgruppe darf unendlich sein. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextSchreier
open State Descent

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Γ X Y : Type} [Group Γ] [MulAction Γ X] [MulAction Γ Y]

theorem finite_fix {S : Set X} (hs : S.Finite) {g : Γ}
    (hm : ∀ x ∈ S, g • x ∈ S) : g ∈ fixS S := by
  let f : S → S := fun x => ⟨g • x.val,hm x x.property⟩
  have inj : Function.Injective f := by
    intro x y he
    have e : g • x.val = g • y.val := congrArg Subtype.val he
    exact Subtype.ext ((MulAction.injective g) e)
  have : Finite S := hs
  intro x
  refine ⟨hm x,fun hx => ?_⟩
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective inj ⟨g • x,hx⟩
  have e : g • y.val = g • x := congrArg Subtype.val hy
  rw [← (MulAction.injective g) e]
  exact y.property

/-- Sind die linken Nebenklassen der Liste unter den Erzeugern
abgeschlossen, so überdecken sie die gesamte erzeugte Gruppe. -/
theorem split {gs ts : List Γ} {K : Subgroup Γ} (root : 1 ∈ ts)
    (step : ∀ g ∈ gs, ∀ t ∈ ts, ∃ u ∈ ts, u⁻¹ * (g*t) ∈ K) :
    ∀ g ∈ cl gs, ∃ u ∈ ts, u⁻¹ * g ∈ K := by
  let π := fun g : Γ => (g : Γ ⧸ K)
  let S := {x | x ∈ ts.map π}
  have sub : cl gs ≤ fixS S := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    apply finite_fix (ts.map π).finite_toSet
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    obtain ⟨u,hu,he⟩ := step g hg t ht
    exact List.mem_map.mpr ⟨u,hu,QuotientGroup.eq.mpr he⟩
  intro g hg
  have h0 : π 1 ∈ S := List.mem_map_of_mem root
  have h1 : π g ∈ S := by
    have h := (sub hg (π 1)).mp h0
    change π (g*1) ∈ S at h
    rwa [mul_one] at h
  obtain ⟨u,hu,he⟩ := List.mem_map.mp h1
  exact ⟨u,hu,QuotientGroup.eq.mp he⟩

/-- ts sind die Transporter vom Startpunkt, ss die verkürzte Liste
der Stabilisatorerzeuger. Es genügt, dass der Transporter des Startpunkts
im Stabilisatorwort liegt. Die übrigen Punkte dürfen mehrfach vorkommen. -/
structure Sheet (gs : List Γ) (y : Y) (ts ss : List Γ) : Prop where
  root : 1 ∈ ts
  paths : ∀ t ∈ ts, t ∈ cl gs
  keeps : ∀ s ∈ ss, s ∈ cl gs ∧ s • y = y
  first : ∀ t ∈ ts, t • y = y → t ∈ cl ss
  edge : ∀ g ∈ gs, ∀ t ∈ ts, ∃ u ∈ ts, u⁻¹ * (g*t) ∈ cl ss

variable {gs ts ss : List Γ} {y : Y}

theorem Sheet.sub (h : Sheet gs y ts ss) : cl ss ≤ stab (cl gs) y :=
  (Subgroup.closure_le _).mpr fun s hs => mem_stab.mpr (h.keeps s hs)

theorem Sheet.reach (h : Sheet gs y ts ss) {g : Γ} (hg : g ∈ cl gs) :
    ∃ t ∈ ts, t⁻¹ * g ∈ cl ss ∧ t • y = g • y := by
  obtain ⟨t,ht,he⟩ := split h.root h.edge g hg
  have hfix := (mem_stab.mp (h.sub he)).2
  rw [mul_smul,inv_smul_eq_iff] at hfix
  exact ⟨t,ht,he,hfix.symm⟩

theorem Sheet.stabilizer (h : Sheet gs y ts ss) : cl ss = stab (cl gs) y := by
  refine le_antisymm h.sub ?_
  intro g hg
  obtain ⟨hg',hgy⟩ := mem_stab.mp hg
  obtain ⟨t,ht,he,hty⟩ := h.reach hg'
  have hm := (cl ss).mul_mem (h.first t ht (hty.trans hgy)) he
  rwa [mul_inv_cancel_left] at hm

theorem Sheet.orbit (h : Sheet gs y ts ss) (z : Y) :
    (∃ g ∈ cl gs, g • y = z) ↔ ∃ t ∈ ts, t • y = z := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨t,ht,_,he⟩ := h.reach hg
    exact ⟨t,ht,he⟩
  · rintro ⟨t,ht,he⟩
    exact ⟨t,h.paths t ht,he⟩

#print axioms Sheet.stabilizer
#print axioms Sheet.orbit
end Gruppen2048.Fifth.ShortNextSchreier
