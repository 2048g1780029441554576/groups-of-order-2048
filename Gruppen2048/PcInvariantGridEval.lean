module

public import Gruppen2048.PcInvariantGridBase

/-!
# Affine Auswertung der Quadrate auf 16 Nebenklassen

Für jeden der 16 Vertreter u werden u², uP und uQ berechnet. Dabei sind
P und Q die Koordinatenvektoren des abelschen Endstücks. Stimmen bei uP
und uQ die unteren vier Bits mit u überein, liest man an den oberen Bits
die Konjugationsbilder ab. Die Prüfung umfasst alle 16 Vertreter.
-/

@[expose] public section

namespace Gruppen2048.PC.Grid

abbrev Point := ℕ × ℕ

def check (g : Grid) (rs : Code) : Bool :=
  (List.range 16).all (fun u =>
    (Quick.fast rs u (16 * g.pack 1 0) % 16 == u) &&
    (Quick.fast rs u (16 * g.pack 0 1) % 16 == u))

def frame (g : Grid) (rs : Code) (u : ℕ) : Point × Point :=
  (g.coord (Quick.fast rs u (16 * g.pack 1 0) / 16),
   g.coord (Quick.fast rs u (16 * g.pack 0 1) / 16))

def linear (A B v : Point) : Point :=
  (v.1 * A.1 + v.2 * B.1, v.1 * A.2 + v.2 * B.2)

def affine (g : Grid) (rs : Code) (u : ℕ) (v : Point) : Point :=
  v + linear (g.frame rs u).1 (g.frame rs u).2 v + g.coord (Quick.fast rs u u / 16)

def killed (g : Grid) (rs : Code) : ℕ → ℕ → Point → Bool
  | 0, u, v => (u == 0) && (v.1 % g.m == 0) && (v.2 % g.n == 0)
  | k+1, u, v => g.killed rs k (Quick.fast rs u u % 16) (g.affine rs u v)

def count (g : Grid) (rs : Code) (k : ℕ) : ℕ :=
  ((List.range 16).map (fun u =>
    countRange (fun h => g.killed rs k u (g.coord h)) (rs.length - 4) 0)).sum

end Gruppen2048.PC.Grid
