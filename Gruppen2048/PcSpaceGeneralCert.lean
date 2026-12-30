module

public import Gruppen2048.PcSpaceFlatCert
public import Gruppen2048.PcSpaceTopCount
public import Gruppen2048.PcSpaceGeneralGood
public import Gruppen2048.PcSpaceGeneralRealizes
public import Gruppen2048.PcSpaceBlock
public import Gruppen2048.PcSpaceBasis
public import Gruppen2048.PcSpacePlaneTotals
public import Gruppen2048.PcGreedyCover

/-! Erweiterungen mit einem ausgeschlossenen Unterraum. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

theorem general_block {d k n m : ℕ} {K : Space.Plane d} {p bs : List ℕ}
    {rs : Code} {t : Code → ℕ → Bool} {gs : Mark.Moves}
    {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}
    (hr : Ready p t rs) (hm : Mark.Marked p rs gs) (hpos : 0 < p.length)
    (hc : GeneralChart K bs (viable rs t))
    (h : Space.RightTable d n ms gens route)
    (hs : CompleteSteps rs bs gs (family d n ms))
    (hgen : ∀ g ∈ gens, Carries rs bs (bitMap d g))
    (hk : Space.Preserves (Space.rightGroup (family d n ms)).subtype K)
    (hv' : Space.number (Space.rightGroup (family d n ms)).subtype (GeneralValid K k) = m) :
    ∃ rows, BasisBlock p k rs rows ∧ rows.length = m := by
  let ρ := (Space.rightGroup (family d n ms)).subtype
  let S := Space.imageRel ρ (GeneralValid K k)
  let I := Space.Spaces ρ (GeneralValid K k)
  have hi : Nat.card I = m := hv'
  obtain ⟨H,_,hh,xs,hp⟩ := hm.sound
  obtain ⟨r,er⟩ := Classical.axiomOfChoice (fun i : I => Quotient.exists_rep i)
  have hb (i : I) := basis_of_space hc.len (r i).property.1
  obtain ⟨ys,hy⟩ := Classical.axiomOfChoice hb
  rw [← hi]
  refine block_of_classes hpos hr hh hp ys
    (fun i => (hy i).2.general_good hc (r i).property (hy i).1) ?_ ?_
  · intro G _ _ hg hcode
    obtain ⟨zs,hgZ,hbz⟩ := good_basis_exists hg hpos hr hcode
    obtain ⟨U,hu,hz⟩ := general_of_basis hc hgZ
    let i : I := Quotient.mk S ⟨U,hu⟩
    have he : Quotient.mk S ⟨U,hu⟩ = Quotient.mk S (r i) := (er i).symm
    obtain ⟨a,ha⟩ := (Space.space_eq_iff ρ (GeneralValid K k) ⟨U,hu⟩ (r i)).mp he
    exact ⟨i,Carries.general_transport (a := a.val) (h.carries hgen a) hc hu (r i).property hz (hy i).2
      hgZ.1 (hy i).1 ha hbz⟩
  · intro G _ _ i j hg h₁ h₂
    have he := hs.same_general hc hm hr hpos (fun a x => (hk a x).symm) (r i).property (r j).property
      (hy i).2 (hy j).2 (hy i).1 (hy j).1 hg h₁ h₂
    exact (er i).symm.trans (((Space.space_eq_iff ρ (GeneralValid K k) (r i) (r j)).mpr he).trans (er j))

end Gruppen2048.PC.Plane
