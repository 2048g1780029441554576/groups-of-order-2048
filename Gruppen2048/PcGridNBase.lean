module

public import Gruppen2048.PcInvariantGrid

/-!
# Beliebig viele Anfangsbits vor einem abelschen Endstück

Die ersten d Erzeuger liefern die Vertreter der Nebenklassen. Für die
beiden Gitterbasisvektoren genügen die Produkte jedes Vertreters mit
diesen Vektoren, um seine gesamte Konjugationswirkung zu bestimmen.
-/

@[expose] public section

namespace Gruppen2048.PC.GridN

open Grid

def check (d : ℕ) (g : Grid) (rs : Code) : Bool :=
  (List.range g.m).all (fun a => (List.range g.n).all (fun b =>
    g.coord (g.pack a b) == (a,b))) &&
  (List.range (2 ^ d)).all (fun u =>
    (Quick.fast rs u (2 ^ d * g.pack 1 0) % 2 ^ d == u) &&
    (Quick.fast rs u (2 ^ d * g.pack 0 1) % 2 ^ d == u))

def frame (d : ℕ) (g : Grid) (rs : Code) (u : ℕ) : Point × Point :=
  (g.coord (Quick.fast rs u (2 ^ d * g.pack 1 0) / 2 ^ d),
   g.coord (Quick.fast rs u (2 ^ d * g.pack 0 1) / 2 ^ d))

def act (d : ℕ) (g : Grid) (rs : Code) (u : ℕ) (v : Point) : Point :=
  linear (frame d g rs u).1 (frame d g rs u).2 v

def affine (d : ℕ) (g : Grid) (rs : Code) (u : ℕ) (v : Point) : Point :=
  v + act d g rs u v + g.coord (Quick.fast rs u u / 2 ^ d)

/-- Ein Vertreter zentralisiert das Endstück genau dann, wenn er die
beiden Basisvektoren zentralisiert. -/
def fixes (d : ℕ) (g : Grid) (rs : Code) (u : ℕ) : Bool :=
  (Quick.fast rs u (2 ^ d * g.pack 1 0) == u + 2 ^ d * g.pack 1 0) &&
  (Quick.fast rs u (2 ^ d * g.pack 0 1) == u + 2 ^ d * g.pack 0 1)

/-- Vertauschbarkeit mit dem Anfangswort w. -/
def comm (d : ℕ) (g : Grid) (rs : Code) (u w : ℕ) (v : Point) : Bool :=
  let a := Quick.fast rs u w
  let b := Quick.fast rs w u
  let X := v + g.coord (a / 2 ^ d)
  let Y := act d g rs w v + g.coord (b / 2 ^ d)
  (a % 2 ^ d == b % 2 ^ d) && (X.1 % g.m == Y.1 % g.m) && (X.2 % g.n == Y.2 % g.n)

def central (d : ℕ) (g : Grid) (rs : Code) (u : ℕ) (v : Point) : Bool :=
  fixes d g rs u && (List.range d).all (fun i => comm d g rs u (2 ^ i) v)

def isOne (g : Grid) (u : ℕ) (v : Point) : Bool :=
  (u == 0) && (v.1 % g.m == 0) && (v.2 % g.n == 0)

/-- Zuerst k-mal quadrieren, danach den gewählten Test ausführen. -/
def power (d : ℕ) (g : Grid) (rs : Code) (f : ℕ → Point → Bool) : ℕ → ℕ → Point → Bool
  | 0, u, v => f u v
  | k+1, u, v => power d g rs f k (Quick.fast rs u u % 2 ^ d) (affine d g rs u v)

def test (d : ℕ) (g : Grid) (rs : Code) : Probe → ℕ → Point → Bool
  | .killed k, u, v => power d g rs (isOne g) k u v
  | .central k, u, v => power d g rs (central d g rs) k u v
  | .both p q, u, v => test d g rs p u v && test d g rs q u v
  | .neg p, u, v => !test d g rs p u v

def count (d : ℕ) (g : Grid) (rs : Code) (p : Probe) : ℕ :=
  ((List.range (2 ^ d)).map (fun u =>
    countRange (fun h => test d g rs p u (g.coord h)) (rs.length - d) 0)).sum

end Gruppen2048.PC.GridN
