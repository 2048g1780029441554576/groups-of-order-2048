module

public import Gruppen2048.LayerOrbComplete
public import Gruppen2048.LayerSeeds5222

/-! Die zwölf Rahmenbahnen sind auch alle durch Labels realisiert.
Die noch ausstehenden Rechnungen innerhalb der Fasern sind getrennt
von der Bahnenzahl. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Pilot5222

theorem orbSurjective :
    Function.Surjective (base : Fourth.Label 5 2 2 2 → Frame 5 2 2 2) := by
  intro b
  obtain ⟨i,P,hp⟩ := orbAll b
  let p : Raw (a i) := (o i).raw 0
  have he : Link (base p.val) b P⁻¹ := by rw [p.property]; exact hp.symm
  obtain ⟨q,hq,_⟩ := he.lift
  exact ⟨q,hq⟩

theorem orbProject :
    Function.Surjective (project : Fourth.Label.Types 5 2 2 2 → Bases 5 2 2 2) := by
  intro x
  obtain ⟨b,rfl⟩ := Quotient.exists_rep x
  obtain ⟨p,rfl⟩ := orbSurjective b
  exact ⟨Quotient.mk _ p,rfl⟩

theorem orbRealized :
    Nat.card (Set.range (project : Fourth.Label.Types 5 2 2 2 → Bases 5 2 2 2)) = 12 := by
  rw [Set.range_eq_univ.mpr orbProject,Nat.card_univ,orbCount]

theorem orbMass :
    profileCount [5,2,2,2] = ∑ i, mass (a i) / Nat.card (stab (a i)) :=
  profile_realized rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) a orbSeparated orbComplete

theorem orbWithStarts (g : Groups a) (codes : ∀ i j, Row a o g i j) :
    profileCount [5,2,2,2] = 171709 := orbAssemble o g codes

#print axioms orbSurjective
#print axioms orbProject
#print axioms orbRealized
#print axioms orbMass
#print axioms orbWithStarts

end Gruppen2048.Binary.Fourth.Layer.Pilot5222
