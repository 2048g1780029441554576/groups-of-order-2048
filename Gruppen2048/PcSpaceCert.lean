module

public import Gruppen2048.PcSpaceSame
public import Gruppen2048.PcSpaceBlock
public import Gruppen2048.PcSpaceBasis
public import Gruppen2048.PcSpaceRealizes
public import Gruppen2048.PcSpaceOrbit
public import Gruppen2048.PcSpaceHole
public import Gruppen2048.PcRankCert

/-!
# Zählen der Erweiterungen mit genau einer ausgeschlossenen Richtung

Jede Bahn zulässiger Unterräume liefert eine Maskenbasis. Die geprüften
Züge identifizieren genau die Basen, die dieselbe Gruppe beschreiben.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

theorem space_block {e n a b c f m : ℕ} {p bs : List ℕ}
    {rs : Code} {t : Code → ℕ → Bool} {gs : Mark.Moves}
    {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}
    (hr : Ready p t rs) (hm : Mark.Marked p rs gs) (hpos : 0 < p.length)
    (hc : HoleChart e bs (viable rs t))
    (h : Space.FamilyCert e n ms gens route)
    (hs : CompleteSteps rs bs gs (family (e+1) n ms))
    (hgen : ∀ g ∈ gens, Carries rs bs (bitMap (e+1) g))
    (ht : Space.totals e ms a b c f) (hn : Space.countThree n a b c f = m) :
    ∃ rows, BasisBlock p 3 rs rows ∧ rows.length = m := by
  let ρ := (Space.rightGroup (family (e+1) n ms)).subtype
  let S := Space.imageRel ρ (ValidSpace 3)
  let I := Space.Spaces ρ (ValidSpace 3)
  have hi : Nat.card I = m := (h.count ht).trans hn
  obtain ⟨H,_,hh,xs,hp⟩ := hm.sound
  obtain ⟨r,er⟩ := Classical.axiomOfChoice (fun i : I => Quotient.exists_rep i)
  have hb (i : I) := basis_of_space hc.len (r i).property.1
  obtain ⟨ys,hy⟩ := Classical.axiomOfChoice hb
  rw [← hi]
  refine block_of_classes hpos hr hh hp ys
    (fun i => (hy i).2.good hc (r i).property (hy i).1) ?_ ?_
  · intro G _ _ hg hcode
    obtain ⟨zs,hmz,hbz⟩ := (tripleBases_cover (viable rs t)).candidates rfl
      (fun _ hz => triple_good hz) hg hpos hr hcode
    have hgZ := triple_good hmz
    obtain ⟨U,hu,hz⟩ := space_of_basis hc hgZ
    let i : I := Quotient.mk S ⟨U,hu⟩
    have he : Quotient.mk S ⟨U,hu⟩ = Quotient.mk S (r i) := (er i).symm
    obtain ⟨a,ha⟩ := (Space.space_eq_iff ρ (ValidSpace 3) ⟨U,hu⟩ (r i)).mp he
    exact ⟨i,Carries.transport (a := a.val) (carries_of_path h hgen a) hc hu (r i).property hz (hy i).2
      hgZ.1 (hy i).1 ha hbz⟩
  · intro G _ _ i j hg h₁ h₂
    have he := hs.same_space hc hm hr hpos h.fixes (r i).property (r j).property
      (hy i).2 (hy j).2 (hy i).1 (hy j).1 hg h₁ h₂
    exact (er i).symm.trans (((Space.space_eq_iff ρ (ValidSpace 3) (r i) (r j)).mpr he).trans (er j))

end Gruppen2048.PC.Plane
