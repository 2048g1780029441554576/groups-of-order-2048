module

public import Gruppen2048.PcSpacePlaneTotals

/-! Die arithmetischen Teilergebnisse der blockweisen Rechnung zusammensetzen. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {e n a b c f v : ℕ} {u : List (List ℕ)}

theorem assemble1 {s1 : Axis}
    {n1 a1 b1 c1 f1 : ℕ}
    (hl : u.length = n) (ho : outerSums e u a b c f)
    (h1 : lineSums e u s1 n1 a1 b1 c1 f1)
    (he : partialMass 4 n a b c f -
      [partialMass 3 n1 a1 b1 c1 f1].sum = v) :
    planeCount e u [s1] = v := by
  unfold planeCount
  rw [ho.eval hl]
  simpa only [List.map_cons, List.map_nil, h1.eval] using he

theorem assemble2 {s1 s2 : Axis}
    {n1 a1 b1 c1 f1 n2 a2 b2 c2 f2 : ℕ}
    (hl : u.length = n) (ho : outerSums e u a b c f)
    (h1 : lineSums e u s1 n1 a1 b1 c1 f1)
    (h2 : lineSums e u s2 n2 a2 b2 c2 f2)
    (he : partialMass 4 n a b c f -
      [partialMass 3 n1 a1 b1 c1 f1, partialMass 3 n2 a2 b2 c2 f2].sum = v) :
    planeCount e u [s1,s2] = v := by
  unfold planeCount
  rw [ho.eval hl]
  simpa only [List.map_cons, List.map_nil, h1.eval, h2.eval] using he

theorem assemble3 {s1 s2 s3 : Axis}
    {n1 a1 b1 c1 f1 n2 a2 b2 c2 f2 n3 a3 b3 c3 f3 : ℕ}
    (hl : u.length = n) (ho : outerSums e u a b c f)
    (h1 : lineSums e u s1 n1 a1 b1 c1 f1)
    (h2 : lineSums e u s2 n2 a2 b2 c2 f2)
    (h3 : lineSums e u s3 n3 a3 b3 c3 f3)
    (he : partialMass 4 n a b c f -
      [partialMass 3 n1 a1 b1 c1 f1, partialMass 3 n2 a2 b2 c2 f2, partialMass 3 n3 a3 b3 c3 f3].sum = v) :
    planeCount e u [s1,s2,s3] = v := by
  unfold planeCount
  rw [ho.eval hl]
  simpa only [List.map_cons, List.map_nil, h1.eval, h2.eval, h3.eval] using he

end Gruppen2048.Binary.Space
