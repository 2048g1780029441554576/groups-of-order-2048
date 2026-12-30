module

public import Gruppen2048.CubicLinePairs

/-! Eine Route beschreibt eine Folge von Basiswechseln aus dem
Zentralisator. Die Matrixrechnung wird nur für die Endpunkte benötigt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Route

abbrev Point := ℕ × ℕ
abbrev Move := List ℕ × List ℕ
abbrev Entry := Point × ℕ
abbrev Path := List ℕ
abbrev Row := Point × Entry × Path

def admissible (d : ℕ) (gs : List ℕ) (p : Point) : Bool :=
  decide (p.1 < 2^d) && decide (p.2 < 2^d) && validPair gs p.1 p.2

def goodMove (d : ℕ) (xs : List ℕ) (z : Move) : Bool :=
  z.1.length == d && z.1.all (fun c => decide (c < 2^d)) && bitRank z.1 == d &&
    dualCheck d z.1 z.2 && commuteCheck d xs z.1

def walk (moves : List Move) : Path → ℕ → ℕ
  | [], x => x
  | j :: js, x => applyBits (moves[j]!).2 (walk moves js x)

def connects (moves : List Move) (js : Path) (p q : Point) : Bool :=
  js.all (fun j => decide (j < moves.length)) && walk moves js p.1 == q.1 &&
    (walk moves js p.2 == q.2 || walk moves js p.2 == q.2 ^^^ q.1)

def okRow (d : ℕ) (gs : List ℕ) (moves : List Move) (tab : List Entry) (r : Row) : Bool :=
  admissible d gs r.1 && tab.contains r.2.1 &&
    connects moves r.2.2 r.2.1.1 r.1

def validTab (d m k : ℕ) (ps : Places) (gs : List ℕ) (tab : List Entry) : Prop :=
  ∀ r ∈ tab, admissible d gs r.1 = true ∧ lineCell d m k ps gs r.1.1 r.1.2 = r.2

def parts (d : ℕ) (gs : List ℕ) (moves : List Move) (tab : List Entry)
    (rs : List Row) : Bool :=
  rs.all (okRow d gs moves tab)

def cost (rs : List Row) : ℕ := (rs.map fun r => r.2.1.2).sum

end Gruppen2048.Binary.Third.Pairing.Route
