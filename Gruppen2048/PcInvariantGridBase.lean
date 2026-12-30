module

public import Gruppen2048.PcSquaresFast

/-!
# Koordinaten für abelsche Endstücke

Die hier benötigten Profile besitzen hinter den ersten vier Erzeugern
ein zyklisches oder zweifach zyklisches Endstück. Im zweiten Fall sind
die Bits beider Koordinaten abwechselnd angeordnet. Die endlichen Tests
prüfen die Koordinaten und beide Einzelschritte für sämtliche Wörter.
-/

@[expose] public section

namespace Gruppen2048.PC

structure Grid where
  m : ℕ
  n : ℕ
  deriving DecidableEq, Repr

namespace Grid

/-- Spreizung der niedrigsten vier Bits auf die Plätze 0, 2, 4, 6. -/
def spread (a : ℕ) : ℕ :=
  (a &&& 1) ||| ((a &&& 2) <<< 1) ||| ((a &&& 4) <<< 2) ||| ((a &&& 8) <<< 3)

def gather (x : ℕ) : ℕ :=
  (x &&& 1) ||| ((x >>> 1) &&& 2) ||| ((x >>> 2) &&& 4) ||| ((x >>> 3) &&& 8)

def pack (g : Grid) (a b : ℕ) : ℕ :=
  if g.n == 1 then a % g.m else spread (a % g.m) ||| (spread (b % g.n) <<< 1)

def coord (g : Grid) (x : ℕ) : ℕ × ℕ :=
  if g.n == 1 then (x, 0) else (gather x, gather (x >>> 1))

def step (g : Grid) (rs : Code) (a b : ℕ) : Bool :=
  let v := g.pack a b
  decide (v < 2 ^ rs.length) &&
    ((v == 0) == (a == 0 && b == 0)) &&
    (Quick.fast rs (g.pack 1 0) v == g.pack (a+1) b) &&
    (Quick.fast rs (g.pack 0 1) v == g.pack a (b+1))

def valid (g : Grid) (rs : Code) : Bool :=
  decide (0 < g.m) && decide (0 < g.n) &&
    (List.range (2 ^ rs.length)).all (fun x =>
      g.pack (g.coord x).1 (g.coord x).2 == x) &&
    (List.range g.m).all (fun a => (List.range g.n).all (g.step rs a))

end Grid

end Gruppen2048.PC
