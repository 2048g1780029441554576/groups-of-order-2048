module
public import Gruppen2048.ShortCatalog
public import Gruppen2048.Pc422BaseFlagBundle
public import Gruppen2048.PcSelectedPairs
public import Gruppen2048.PcJourneyLookup
public import Gruppen2048.PcGrowPiece
public import Gruppen2048.PcGrowMask
public import Gruppen2048.PcGrowStart
public import Gruppen2048.PcJourneySound
public import Gruppen2048.PcRowListed
public import Gruppen2048.PcNoLastPlane

@[expose] public section
namespace Gruppen2048.PC.Mark.Slope
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 65536
variable {rs ss : Code} {p : List ℕ} {gs : Moves} {k n b : ℕ}

def Record.nextFrame (a : Record) (r : Code) (n b k : ℕ) : Bool :=
  decide (r.length = n + b) && (List.range b).all (fun i => directTerminal r (n+i)) &&
  (reducedAxes r == a.plan.axes) && (layerMask n b r == a.plan.mask) &&
  a.plan.guided (a.hints.map Prod.fst) &&
  (a.plan.roots.map a.plan.colour == List.range k)

theorem Record.nextCount (hm : Marked p rs gs) (hr : Ready p (growsLayer n b) rs)
    (hpos : 0 < p.length) (d : Record) (hh : d.rest rs gs 0 = true)
    (hc : d.nextFrame rs n b k = true) : BlockSize p 1 [rs] k := by
  obtain ⟨H,_,_,ys,hp⟩ := hm.sound
  simp only [nextFrame,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,reducedAxes_eq] at hc
  obtain ⟨⟨⟨⟨⟨hl,ht⟩,he⟩,hmask⟩,hg⟩,hnum⟩ := hc
  have hv := Plan.viable_layer (u := d.plan) ⟨H,_,ys,hp⟩ hr.1 hl ht he hmask
  have hints := thin_sound ⟨H,_,ys,hp⟩ hr.1 (show thinHints rs d.plan d.actions gs d.hints = true from hh)
  have ha := testHints_sound hp hr.1 he hints
  have hn : (d.plan.roots.map d.plan.colour).Nodup := hnum.symm ▸ List.nodup_range
  have hb := basis hm hr hpos hv ha hg hn
  have len : (singleBases d.plan.roots).length + 0 = k := by
    simpa [singleBases] using congrArg List.length hnum
  exact len ▸ BlockSize.cons hb BlockSize.nil

theorem nextEmpty (hr : Ready p (growsLayer n b) rs) (hpos : 0 < p.length)
    (hv : viable rs (growsLayer n b) = []) : BlockSize p 1 [rs] 0 := by
  have h := (singleBases_cover _).empty hv hr hpos rfl
  exact BlockSize.cons h BlockSize.nil
end Gruppen2048.PC.Mark.Slope

#print axioms Gruppen2048.PC.Mark.Slope.Record.nextCount
#print axioms Gruppen2048.PC.Mark.Slope.nextEmpty
