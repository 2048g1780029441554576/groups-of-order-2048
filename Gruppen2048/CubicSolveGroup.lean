module

public import Gruppen2048.CubicSolveMove

/-! Die Wachstumsschranke für Gruppen: Eine Elterngruppe mit Schichten d,e
besitzt genau dann Nachkommen mit letzter Schicht h, wenn h höchstens die
Dimension des Lösungsraums ist. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e h : ℕ}

/-- Für jede Darstellung des Quotienten gilt die Schranke. -/
theorem group_solve_bound {G : Type} [Group G] [Finite G] (hg : PC.HasShape G [d,e,h])
    (s : Family d e) (a : (G ⧸ series G 2) ≃* Twist s) :
    h ≤ Module.finrank F (solveSpace s) := by
  obtain ⟨t,⟨A⟩⟩ := frame_exists hg
  obtain ⟨S,B,r,u,hu,⟨i⟩⟩ := A.standard_exists
  obtain ⟨hc,hf⟩ := (Layers.Model.exists_shape_iff t S B).mp ⟨r,u,hu,hg.iso i.symm⟩
  rw [solve_finrank_twist (a.symm.trans A.parent)]
  exact solve_bound hc hf

/-- Fassung mit einer beliebigen Elterngruppe. -/
theorem no_descendant {H : Type} [Group H] {s : Family d e} (b : H ≃* Twist s)
    (hs : Module.finrank F (solveSpace s) < h) {G : Type} [Group G] [Finite G]
    (hg : PC.HasShape G [d,e,h]) : IsEmpty ((G ⧸ series G 2) ≃* H) :=
  ⟨fun a => (group_solve_bound hg s (a.trans b)).not_gt hs⟩

/-- Jede Gruppe des Profils hat einen Elternteil, der die Schranke erfüllt. -/
theorem group_solve_exists {G : Type} [Group G] [Finite G] (hg : PC.HasShape G [d,e,h]) :
    ∃ s : Family d e, Nonempty ((G ⧸ series G 2) ≃* Twist s) ∧
      h ≤ Module.finrank F (solveSpace s) := by
  obtain ⟨s,⟨A⟩⟩ := frame_exists hg
  exact ⟨s,⟨A.parent⟩,group_solve_bound hg s A.parent⟩

namespace Datum

/-- Der Quotient des Modells nach seiner letzten Schicht ist die Elterngruppe. -/
theorem parent_iso (A : Datum d e h) (a : Pair d → Vec h) :
    Nonempty ((Layers.Model (A.law a) ⧸ series (Layers.Model (A.law a)) 2) ≃* Twist A.s) := by
  let G := Layers.Model (A.law a)
  let f : G →* Twist A.s := Layers.Model.down (A.law a) (A.over a)
  have hs : Function.Surjective f := Layers.Model.down_surjective _ _
  have hz : Function.Injective (Layers.Model.lastElt (A.law a)) := Layers.Model.last_inj _
  have hle : series G 2 ≤ f.ker := by
    intro g hg
    obtain ⟨z,_,he⟩ := (Layers.Model.mem_lastSub _ _ _).mp (Layers.Model.second_le _ hg)
    exact (Layers.Model.down_eq_one _ (A.over a) g).mpr ⟨z,he⟩
  have hc : Nat.card (series G 2) = 2^h := (A.shape a 2).trans (by simp)
  have hk : Nat.card f.ker ≤ 2^h := by
    have : Finite (Vec h) := inferInstance
    let k : Vec h → f.ker := fun z => ⟨Layers.Model.lastElt (A.law a) z,
      (Layers.Model.down_eq_one _ (A.over a) _).mpr ⟨z,rfl⟩⟩
    have hk : Function.Surjective k := by
      rintro ⟨g,hg⟩
      obtain ⟨z,he⟩ := (Layers.Model.down_eq_one _ (A.over a) g).mp hg
      exact ⟨z,Subtype.ext he⟩
    exact (Nat.card_le_card_of_surjective k hk).trans_eq (carrier_card_vec h)
  have hfin : Finite f.ker := by
    have : Finite (Vec h) := inferInstance
    refine Finite.of_surjective (fun z : Vec h => (⟨Layers.Model.lastElt (A.law a) z,
      (Layers.Model.down_eq_one _ (A.over a) _).mpr ⟨z,rfl⟩⟩ : f.ker)) ?_
    rintro ⟨g,hg⟩
    obtain ⟨z,he⟩ := (Layers.Model.down_eq_one _ (A.over a) g).mp hg
    exact ⟨z,Subtype.ext he⟩
  have he : series G 2 = f.ker :=
    Subgroup.eq_of_le_of_card_ge hle (hk.trans_eq hc.symm)
  exact ⟨(QuotientGroup.quotientMulEquivOfEq he).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hs)⟩

end Datum

/-- Eine Elterngruppe hat genau dann Nachkommen mit letzter Schicht h,
wenn h höchstens die Dimension von T(q) ist. -/
theorem descendant_iff (s : Family d e) (h : ℕ) :
    (∃ (G : Type) (_ : Group G) (_ : Finite G), PC.HasShape G [d,e,h] ∧
      Nonempty ((G ⧸ series G 2) ≃* Twist s)) ↔ h ≤ Module.finrank F (solveSpace s) := by
  constructor
  · rintro ⟨G,_,_,hg,⟨a⟩⟩
    exact group_solve_bound hg s a
  · intro hh
    obtain ⟨S,B,hc,hf⟩ := (solve_exists_iff s h).mpr hh
    let A : Datum d e h := ⟨s,S,B,hc,hf⟩
    have hg := A.shape 0
    have hcard : Nat.card (Layers.Model (A.law 0)) ≠ 0 := by
      rw [PC.shape_card hg]
      positivity
    exact ⟨Layers.Model (A.law 0),inferInstance,Nat.finite_of_card_ne_zero hcard,hg,A.parent_iso 0⟩

end Gruppen2048.Binary.Third
