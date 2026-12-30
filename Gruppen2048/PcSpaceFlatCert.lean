module

public import Gruppen2048.PcSpaceFlatChart
public import Gruppen2048.PcSpaceFlatGood
public import Gruppen2048.PcSpaceFlatRealizes
public import Gruppen2048.PcSpaceBlock
public import Gruppen2048.PcSpaceBasis
public import Gruppen2048.PcSpacePlaneTotals
public import Gruppen2048.PcGreedyCover

/-! Vierdimensionale Erweiterungen mit einer ausgeschlossenen Ebene. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

theorem good_basis_exists {p : List ℕ} {k : ℕ} {t : Code → ℕ → Bool} {rs : Code}
    {G : Type} [Group G] [Finite G] (hg : HasShape G (p ++ [k]))
    (hpos : 0 < p.length) (hr : Ready p t rs)
    (hc : HasCode (G ⧸ series G p.length) rs) :
    ∃ ys, GoodBasis k (viable rs t) ys ∧ HasBasis p k G (rs,ys) := by
  classical
  let vs := viable rs t
  let rows := (greedyBases vs k).filter (fun ys => decide (GoodBasis k vs ys))
  have cover : BasisCover k vs rows := by
    intro d hz hv
    obtain ⟨bs,hb,hl,hp⟩ := greedyBases_prefix d hz hv k (Nat.le_refl k)
    exact ⟨bs, List.mem_filter.mpr ⟨hb, decide_eq_true
      (show GoodBasis k vs bs from ⟨hl,fun a ha => hv a (hp.2.2 a ha)⟩)⟩,hp.1⟩
  have hw (bs) (hb : bs ∈ rows) : GoodBasis k vs bs :=
    of_decide_eq_true (List.mem_filter.mp hb).2
  obtain ⟨bs,hb,ha⟩ := cover.candidates rfl hw hg hpos hr hc
  exact ⟨bs,hw bs hb,ha⟩

theorem flat_block {e n m : ℕ} {p bs : List ℕ}
    {rs : Code} {t : Code → ℕ → Bool} {gs : Mark.Moves}
    {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}
    (hr : Ready p t rs) (hm : Mark.Marked p rs gs) (hpos : 0 < p.length)
    (hc : FlatChart e bs (viable rs t))
    (h : Space.RightTable (e+2) n ms gens route)
    (hs : CompleteSteps rs bs gs (family (e+2) n ms))
    (hgen : ∀ g ∈ gens, Carries rs bs (bitMap (e+2) g))
    (hk : Space.keepsPlane ms = true) (xs : List Space.Axis)
    (hv : Space.coversAxes ms xs = true)
    (hn : xs.Pairwise (fun s u => ms.all (fun v => applyBits v s.code != u.code) = true))
    (hv' : Space.planeCount e ms xs = m) :
    ∃ rows, BasisBlock p 4 rs rows ∧ rows.length = m := by
  let ρ := (Space.rightGroup (family (e+2) n ms)).subtype
  let S := Space.imageRel ρ (FlatValid 4)
  let I := Space.Spaces ρ (FlatValid 4)
  have hi : Nat.card I = m := (h.count_plane hk xs hv hn).trans hv'
  obtain ⟨H,_,hh,xs,hp⟩ := hm.sound
  obtain ⟨r,er⟩ := Classical.axiomOfChoice (fun i : I => Quotient.exists_rep i)
  have hb (i : I) := basis_of_space hc.len (r i).property.1
  obtain ⟨ys,hy⟩ := Classical.axiomOfChoice hb
  rw [← hi]
  refine block_of_classes hpos hr hh hp ys
    (fun i => (hy i).2.flat_good hc (r i).property (hy i).1) ?_ ?_
  · intro G _ _ hg hcode
    obtain ⟨zs,hgZ,hbz⟩ := good_basis_exists hg hpos hr hcode
    obtain ⟨U,hu,hz⟩ := flat_of_basis hc hgZ
    let i : I := Quotient.mk S ⟨U,hu⟩
    have he : Quotient.mk S ⟨U,hu⟩ = Quotient.mk S (r i) := (er i).symm
    obtain ⟨a,ha⟩ := (Space.space_eq_iff ρ (FlatValid 4) ⟨U,hu⟩ (r i)).mp he
    exact ⟨i,Carries.flat_transport (a := a.val) (h.carries hgen a) hc hu (r i).property hz (hy i).2
      hgZ.1 (hy i).1 ha hbz⟩
  · intro G _ _ i j hg h₁ h₂
    have he := hs.same_flat hc hm hr hpos (fun a x => (h.preserves hk a x).symm) (r i).property (r j).property
      (hy i).2 (hy j).2 (hy i).1 (hy j).1 hg h₁ h₂
    exact (er i).symm.trans (((Space.space_eq_iff ρ (FlatValid 4) (r i) (r j)).mpr he).trans (er j))

end Gruppen2048.PC.Plane
