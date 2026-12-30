module

public import Gruppen2048.CubicFoldBitLaw
public import Gruppen2048.CubicFoldTest
public import Gruppen2048.CubicFoldCat
public import Gruppen2048.CubicWordRank
public import Gruppen2048.CubicLinePairs

/-! # Die ausführbare Zählformel für Fall I mit zweiter Schicht der Dimension zwei

Zu festen Marken C, b, μ ist die Zahl der Paare (q,τ) mit kubischer Bedingung und
Fixpunktbedingung ein linearer Rang. Die Bedingung q ∈ N wird durch einen zweiten
Rang erfasst. -/

@[expose] public section

namespace Gruppen2048.Chain.Cell

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold (Test bitLaw catBits)

/-- Gesetzesworte aller Monome mit Zielwert u. -/
def table (d m : ℕ) (ps : Places) (ts : List Test) (u : ℕ) : List ℕ :=
  (List.range m).map fun p => pack (bitLaw d ps[p]! u) ts

def slackWords (d m : ℕ) (ps : Places) (fs : List ℕ) (C b mu : ℕ) : List ℕ :=
  lineWord ps C b :: (deltaWords m fs ++ (supportWords d ps C ++ (List.range d).map fun i => productWord ps mu (2^i)))

def qWord (n : ℕ) (tab fs : List ℕ) (w : ℕ) : ℕ :=
  catBits n (applyBits tab w) (w ^^^ applyBits fs w)

def restWords (d m : ℕ) (ps : Places) (ts : List Test) (gs : List ℕ) (C b mu : ℕ) : List ℕ :=
  (List.range d).map (fun i => catBits ts.length (applyBits (table d m ps ts (2^i)) (lineWord ps C b))
      ((2^i ^^^ applyBits gs (2^i)) <<< m)) ++
    (table d m ps ts (C ^^^ 2^d) ++ [(lineWord ps C b ^^^ (mu <<< m)) <<< ts.length])

def cell (d m : ℕ) (ps : Places) (ts : List Test) (gs fs : List ℕ) (C b mu : ℕ) : ℕ :=
  let W := slackWords d m ps fs C b mu
  let tab := table d m ps ts mu
  let rest := restWords d m ps ts gs C b mu
  let N := ts.length + (m + d)
  let r := boundedRank m W
  let K := m + 1 + if C = 0 then 0 else 1
  let r1 := boundedRank N ((List.range m).map (fun p => qWord ts.length tab fs (2^p)) ++ rest)
  let r2 := boundedRank N (W.map (qWord ts.length tab fs) ++ rest)
  2^(m-r) * (2^(m+K-r1) + 2^(r+K-r2) - 4)

def fixedCodes (d : ℕ) (gs : List ℕ) : List ℕ := (List.range (2^d)).filter fun x => applyBits gs x == x

def total (d m : ℕ) (ps : Places) (ts : List Test) (gs : List ℕ) : ℕ :=
  let fs := coeffWords ps gs
  ((linePairs d gs).map fun p => ((fixedCodes d gs).map fun mu => cell d m ps ts gs fs p.1 p.2 mu).sum).sum

end Gruppen2048.Chain.Cell
