module

public import Gruppen2048.CubicLinePairs
public import Gruppen2048.CubicWordRank
public import Gruppen2048.Substitution6

/-! One radical coordinate. For each fixed character, count invariant planes by incidence with three kinds of vectors. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

def columns (d : ℕ) (ps : Places) (n : ℕ) :=
  (List.range d).map (fun i => productWord ps n (2^i))

def image (f xs : List ℕ) := xs.map (applyBits f)

def stack (m : ℕ) (xs ys : List ℕ) :=
  (xs.zip ys).map (fun p => p.1 + (p.2 <<< m))

def count (d m : ℕ) (ys zs : List ℕ) (r : ℕ) (ds : List ℕ) : ℕ :=
  2 ^ (d + r - boundedRank (m+d) (ys ++ stack m zs ds))

structure Flags where
  d : ℕ
  D : List ℕ
  J : List ℕ
  E : List ℕ
  f : ℕ
  planes : ℕ
  weight : ℕ

def flags (d : ℕ) (g : List ℕ) : Flags :=
  let D := deltaWords d g
  let J := image D D
  let E := deltaWords d (image g D)
  let f := 2^(d - boundedRank d D)
  let nf := (f-1)*(f-2)/6
  let nj := (2^(d - boundedRank d J) - f)/2
  let ne := (2^(d - boundedRank d E) - 1)/3
  ⟨d,D,J,E,f,nf+nj+ne,4*nf+2*nj+ne⟩

def Flags.meet (b : Flags) (m : ℕ) (ys zs : List ℕ) : ℕ :=
  let r := boundedRank m ys
  let c := count b.d m ys zs r
  let fixed := c b.D
  let skew := c b.J
  let field := c b.E
  let root := count b.d m ys (image zs b.D) r b.J / b.f
  b.weight + 2*(fixed-1)*(b.f-2) + (root-1)*b.f + 2*(skew-fixed) + (field-1)

def Flags.intermediate (b : Flags) : ℕ :=
  b.f * b.meet b.d b.D ((List.range b.d).map fun i => 2^i) / 4 - b.weight

def Flags.large (b : Flags) (m : ℕ) (T C : List ℕ) : ℕ :=
  let N := T ++ C
  let H := image T N
  let t := 2^(m - boundedRank m T)
  let u := 2^(boundedRank m N - boundedRank m H)
  let v := 2^(m - boundedRank m N)
  v * ((t * b.meet m T C + u * b.meet m H C)/4 - 2*b.weight) / 2

def Flags.small (b : Flags) (m : ℕ) (ps : Places) (T C : List ℕ) (n : ℕ) : ℕ :=
  let B := C ++ supportWords b.d ps n
  let r := boundedRank m B
  let s := boundedRank m (image T B)
  let t := 2^(m - boundedRank m (T ++ B))
  t * (2^(r-s) * b.planes - b.weight)

def Flags.pair (b : Flags) (m : ℕ) (ps : Places) (T C : List ℕ) (n : ℕ) : ℕ :=
  b.intermediate * 2^(m - boundedRank m (T ++ C ++ columns b.d ps n)) + b.small m ps T C n

def row (d m : ℕ) (ps : Places) (g : List ℕ) (c : ℕ) : ℕ :=
  let b := flags d g
  let T := deltaWords m (coeffWords ps g)
  let C := columns d ps c
  b.large m T C + b.small m ps T C 0 +
    (((List.range (2^d)).filter (validPair g c)).map (b.pair m ps T C)).sum

def mass (d m : ℕ) (ps : Places) (g : List ℕ) : ℕ :=
  (((List.range (2^d)).filter (fun c => c != 0 && applyBits g c == c)).map (row d m ps g)).sum

end Gruppen2048.Binary.Fourth.Flat.Incidence
