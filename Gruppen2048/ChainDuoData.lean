module

public import Gruppen2048.ChainDuoPiece
public import Gruppen2048.ChainKernData

/-! # Prüfung der Daten einer Zelle als ein Wahrheitswert (d = 4, e = 4) -/

@[expose] public section

namespace Gruppen2048.Chain.Two.Duo

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC Gruppen2048.PC.Mark
open Gruppen2048.Flat.Mask (Word act edge Orbits)

def frameOK (y : Typ) (c : ℕ) (r : Raw) : Bool :=
  boundB (rowR y c :: rowsU y c) && basisOK (rowsU y c) r.bs r.pv && r.bs.length == r.m+1 &&
    r.gens.all (fun g => g.word == [] || r.gs.contains g.word) && r.gs.all (fun w => r.gens.any fun g => g.word == w) &&
    r.pv[r.m]? == some 25 && r.bs.all (fun b => !b.testBit 29 && (!b.testBit 32 && !b.testBit 34)) && Mod.spanOK y c r.ls

def gensOK (y : Typ) (c : ℕ) (r : Raw) : Bool := r.gens.all fun g => g.ok (rowR y c) (rowsU y c) r.bs r.m

def piece {y : Typ} {c : Bits} (r : Raw) (h1 : frameOK y c r = true) (h2 : gensOK y c r = true) (h3 : autoOK y c r.gens r.lv = true) :
    Piece y c := by
  simp only [frameOK,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq,Bool.or_eq_true,List.contains_iff_mem,Bool.not_eq_true'] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨a1,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩,a7⟩,a8⟩ := h1
  exact { r with
    bounded := boundB_sound a1, basis := basisOK_sound a2, len := a3, ok := List.all_eq_true.mp h2, words := a4, words' := a5
    auto := h3, top := a6, low := a7, span := a8 }


/-- Eine Zelle mit bekannter Bahnenzahl. -/
def Room (y : Typ) (c : Bits) (n : ℕ) : Prop := ∃ p : Piece y c, Nat.card (Orbits p.m p.gs) = n

theorem room {y : Typ} {c : Bits} {n : ℕ} (r : Raw) (h1 : frameOK y c r = true) (h2 : gensOK y c r = true)
    (h3 : autoOK y c r.gens r.lv = true) (h4 : Nat.card (Orbits r.m r.gs) = n) : Room y c n := ⟨piece r h1 h2 h3,h4⟩

end Gruppen2048.Chain.Two.Duo
