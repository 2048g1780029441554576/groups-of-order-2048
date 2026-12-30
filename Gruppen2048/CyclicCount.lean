module

public import Gruppen2048.CyclicProfile
public import Gruppen2048.MarkedUpper
public import Gruppen2048.MarkedLower
public import Gruppen2048.MarkedModel

/-! Die Zerlegung zyklischer Profile in den zentralen und nichtzentralen Anteil. -/

@[expose] public section

namespace Gruppen2048

open Binary

theorem marked_count (d : ℕ) : Nat.card (MarkedTypes d) = d :=
  le_antisymm (Marked.upper d) (MarkedLower.marked_lower d)

section

variable {G H : Type} [Group G] [Group H]

theorem central_map (e : G ≃* H) (h : series G 1 ≤ Subgroup.center G) :
    series H 1 ≤ Subgroup.center H := by
  rw [← series_iso e]
  rintro _ ⟨x,hx,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨u,rfl⟩ := e.surjective y
  exact (map_mul e _ _).symm.trans ((congrArg e (Subgroup.mem_center_iff.mp (h hx) u)).trans
    (map_mul e _ _))

theorem central_iff (e : G ≃* H) :
    series G 1 ≤ Subgroup.center G ↔ series H 1 ≤ Subgroup.center H :=
  ⟨central_map e,central_map e.symm⟩

theorem transfer_cyclic (e : G ≃* H) {h : ℕ} (hc : IsCyclic (series G 1))
    (ho : Nat.card (series G 1) = 2^h) :
    IsCyclic (series H 1) ∧ Nat.card (series H 1) = 2^h := by
  rw [← series_iso e]
  exact ⟨isCyclic_of_surjective (e.subgroupMap _) (e.subgroupMap _).surjective,
    (Subgroup.card_map_of_injective e.injective).trans ho⟩

end

def centralFirst (t : T) : Prop := Quotient.lift
  (fun a : Law 2048 => series (Carrier a) 1 ≤ Subgroup.center (Carrier a))
  (by
    rintro a b h
    obtain ⟨e⟩ := (show Nonempty (Carrier a ≃* Carrier b) from h)
    exact propext (central_iff e)) t

abbrev CentralPart (d h : ℕ) :=
  {t : T // profile t = cyclicShape d h ∧ centralFirst t}

abbrev OtherPart (d h : ℕ) :=
  {t : T // profile t = cyclicShape d h ∧ ¬centralFirst t}

theorem split_cyclic (d h : ℕ) :
    profileCount (cyclicShape d h) = Nat.card (CentralPart d h) + Nat.card (OtherPart d h) := by
  classical
  let X := {t : T // profile t = cyclicShape d h}
  let l : CentralPart d h ≃ {t : X // centralFirst t.val} :=
    ⟨fun t => ⟨⟨t.val,t.property.1⟩,t.property.2⟩, fun t => ⟨t.val.val,t.val.property,t.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let r : OtherPart d h ≃ {t : X // ¬centralFirst t.val} :=
    ⟨fun t => ⟨⟨t.val,t.property.1⟩,t.property.2⟩, fun t => ⟨t.val.val,t.val.property,t.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_sum]
  exact (Nat.card_congr ((Equiv.sumCongr l r).trans (Equiv.sumCompl (fun t : X => centralFirst t.val)))).symm

/-- Eine Modellfamilie zählt genau dann die vorgegebene Teilmenge, wenn
jedes Modell in der Teilmenge liegt, die Familie sie überdeckt und die
Äquivalenz der Parameter genau der Isomorphie der Modelle entspricht. -/
theorem count_models {I : Type} (r : Setoid I) (P : T → Prop) (M : I → Type)
    [∀ i, Group (M i)] [∀ i, Finite (M i)] (card : ∀ i, Nat.card (M i) = 2048)
    (inside : ∀ (i : I) (a : Law 2048), (Carrier a ≃* M i) → P (isoType a))
    (cover : ∀ a : Law 2048, P (isoType a) → ∃ i, Nonempty (Carrier a ≃* M i))
    (classify : ∀ i j, Nonempty (M i ≃* M j) ↔ r.r i j) :
    Nat.card {t : T // P t} = Nat.card (Quotient r) := by
  choose law iso using (fun i => represented (M i) (card i))
  have eq (s t : I) : isoType (law s) = isoType (law t) ↔ r.r s t := by
    rw [isoType_eq_iff, ← classify]
    exact ⟨fun ⟨e⟩ => ⟨((iso s).some.symm.trans e).trans (iso t).some⟩,
      fun ⟨e⟩ => ⟨((iso s).some.trans e).trans (iso t).some.symm⟩⟩
  let f : Quotient r → {t : T // P t} :=
    Quotient.lift (fun s => ⟨isoType (law s), inside s _ (iso s).some⟩)
      (fun s t hst => Subtype.ext ((eq s t).mpr hst))
  have hf : Function.Bijective f := by
    constructor
    · intro u v
      refine Quotient.inductionOn₂ u v ?_
      intro x y he
      exact Quotient.sound ((eq x y).mp (congrArg Subtype.val he))
    · rintro ⟨t, ht⟩
      obtain ⟨a, rfl⟩ := Quotient.exists_rep t
      obtain ⟨s, ⟨e⟩⟩ := cover a ht
      exact ⟨Quotient.mk r s, Subtype.ext ((isoType_eq_iff _ _).mpr ⟨(iso s).some.trans e.symm⟩)⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

end Gruppen2048
