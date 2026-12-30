module

public import Gruppen2048.QuarticFlatIncidence
public import Gruppen2048.CubicFoldTest
public import Gruppen2048.Substitution4
public import Gruppen2048.Substitution5

/-! Packed linear systems for several radical coordinates. The output blocks enforce membership, the lift, equivariance and the cubic obstruction. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing

open Incidence

def support (d : ℕ) (ps : Places) (u : ℕ) :=
  if u.testBit d then supportWords d ps u else Incidence.columns d ps u

def positions (m : ℕ) (vs : List ℕ) (j w : ℕ) :=
  ((List.range vs.length).map fun i => if vs[i]!.testBit j then w <<< (m*i) else 0).foldr Nat.xor 0

def testCol (d : ℕ) (ps : Places) (ts : List Fold.Test) (u p : ℕ) :=
  pack (Fold.bitLaw d ps[p]! u) ts

def varCol (d m : ℕ) (ps : Places) (ts : List Fold.Test) (fs as us bs : List ℕ)
    (x j p : ℕ) :=
  let w := 2^p
  let f := fs[p]!
  let u := us[j]!
  let bv := positions m bs j w
  let av := positions m as j w ^^^ (f <<< (m*j))
  let lift := if u.testBit d then f ^^^ w else 0
  let mask := if x.testBit j then w else 0
  let law := testCol d ps ts u p
  let l := m*(1+bs.length)
  let r := l+m*as.length
  mask ^^^ (bv <<< m) ^^^ (av <<< l) ^^^ (lift <<< r) ^^^ (law <<< (r+m))

def jointRank (d m : ℕ) (ps : Places) (g : List ℕ) (c : ℕ) (js as us bs : List ℕ) (x : ℕ) :=
  let ts := Fold.tests d
  let k := as.length
  let fs := coeffWords ps g
  let ds := deltaWords m fs
  let zs := js.map (productWord ps c)
  let N := ds ++ Incidence.columns d ps c ++ us.flatMap (support d ps)
  let r := m*(1+bs.length) + m*k
  let base := ((List.range (bs.length+k)).flatMap fun i => zs.map fun z => z <<< (m*(1+i)))
  let lift := (image ds zs).map fun z => z <<< r
  let law := (List.range m).map fun p => testCol d ps ts c p <<< (r+m)
  let vars := (List.range k).flatMap fun j =>
    (List.range m).map fun p => varCol d m ps ts fs as us bs x j p
  boundedRank (r+m+ts.length) (N ++ base ++ lift ++ law ++ vars)

def exponent (d m : ℕ) (ps : Places) (g : List ℕ) (c : ℕ) (js as us bs : List ℕ) (x : ℕ) :=
  m*(as.length+2) + js.length*(bs.length+1) - jointRank d m ps g c js as us bs x

end Gruppen2048.Binary.Fourth.Flat.Joint
