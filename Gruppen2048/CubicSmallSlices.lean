module

public import Gruppen2048.CubicSmallChunks

/-! Compute the identity in one packed batch, then split each of the
other classes into intervals of the ordered list of planes. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Ticket

open Pairing Wide Wide.Three Support Packed

variable {d n e t h w m i k a b : ℕ} {ps : Places} {L : List Charts.Chart}
  {rs : List ℕ} {R : Ticket}

theorem first (R : Ticket) (hp : GoodPlaces d n ps) (D : Data n t) (hv : D.Valid d e m ps)
    (ht : R.ready d e t n ps D.rows = true) (hu : R.cls.as = units d)
    (hc : Charts.complete t h L = true) (hm : 0 < h*n)
    (A : List (Shape h t)) (hn : (A.map Shape.p).Nodup) (hh : h ≤ t)
    (hs : size (A.map Shape.chart) = frames t h / frames h h)
    (hr : m*h ≤ w) (hl : d*e ≤ w)
    (hb : size (A.map Shape.chart) * 2^(d*e) < base w - 1)
    (ha : D.value d e m w ps A = a) : R.quick d e h n ps D.rows L = a := by
  obtain ⟨P,hP,hval⟩ := R.value_eq hp (family_rows hp hv.1) ht hc
  rw [hu] at hP
  have he : P = 1 := Subtype.ext (encodes_eq hP (units_ok d))
  rw [← ha,D.value_eq hp hv (family_rows hp hv.1) A hn hh hs hr hl hb,← he,hval]
  simp only [quick,value,quick_eq hm]

theorem merge (ha : R.quick d e h n ps rs ((L.drop i).take k) = a)
    (hb : R.quick d e h n ps rs (L.drop (i+k)) = b) :
    R.quick d e h n ps rs (L.drop i) = a+b := by
  rw [← ha,← hb,← List.drop_drop]
  simp only [quick,← List.sum_append,← List.map_append,List.take_append_drop]

#print axioms first
#print axioms merge

end Gruppen2048.Binary.Third.Small.Ticket
