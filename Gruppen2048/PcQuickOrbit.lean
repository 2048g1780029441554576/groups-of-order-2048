module

public import Gruppen2048.PcMarkQuick
public import Gruppen2048.PcMarkBlock

/-!
Der Isomorphiezeuge belegt zugleich, dass ein Bahnpunkt realisierbar ist.
Deshalb muss bei der Normierung nur die Länge und das Verschwinden der
Pivotbits geprüft werden. Auch die beschleunigte Multiplikation liefert
die ursprüngliche Prüfaussage.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

def Change.quick (rs : Code) (b : ℕ) (g : Change) : Bool :=
  let t := liftCode rs b
  quickMap t t (fixLast rs g.img) g.pre

def Point.quick (rs : Code) (b : ℕ) (s : Point) : Bool :=
  let a := fixLast rs s.img
  let t := liftCode rs b
  decide (s.tag < 2 ^ liftSize rs) && (pivots rs).all (fun i => !(s.tag.testBit i)) &&
    quickMap (liftCode rs s.tag) t a s.pre && (s.tag != b || s.img == ident rs.length)

def Orbit.quick (o : Orbit) (rs : Code) (gs : Moves) (b : ℕ) : Bool :=
  o.autos.all (Change.quick rs b) &&
  o.points.any (fun s => s.img == ident rs.length) &&
  o.table.all (fun r => r.1.quick rs b && o.edges rs r.1 gs r.2)

variable {rs : Code} {b : ℕ} {o : Orbit} {gs : Moves}

theorem Point.of_quick (hb : Bounded rs) (hr : Realizes (liftCode rs b))
    {s : Point} (hq : s.quick rs b = true) : s.valid rs b = true := by
  simp only [quick,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true'] at hq
  obtain ⟨hm,hc⟩ := quickMap_sound hr (liftCode_bounded hb b) hq.1.2
  simp only [valid,Bool.and_eq_true,List.contains_iff_mem]
  refine ⟨⟨⟨?_,hm⟩,hc⟩,hq.2⟩
  apply (mem_solutions hb s.tag (pivots rs)).mpr
  obtain ⟨G,_,xs,hp⟩ := hr
  exact ⟨hq.1.1.1,⟨G,_,_,presents_substW hp (by simp) hm hc⟩,hq.1.1.2⟩

theorem Orbit.of_quick (hb : Bounded rs) (hr : Realizes (liftCode rs b))
    (hq : o.quick rs gs b = true) : o.check rs gs b = true := by
  simp only [quick,Bool.and_eq_true,List.all_eq_true] at hq
  simp only [check,Bool.and_eq_true,List.all_eq_true]
  refine ⟨⟨?_,hq.1.2⟩,fun r h => ⟨Point.of_quick hb hr (hq.2 r h).1,(hq.2 r h).2⟩⟩
  intro g h
  simp only [Change.valid,Bool.and_eq_true]
  exact quickMap_sound hr (liftCode_bounded hb b) (hq.1.1 g h)

theorem Branch.checked {p : List ℕ} {d : ℕ} {bs : List ℕ} (br : Branch p rs gs d bs)
    (hm : b ∈ bs) (hq : o.quick rs gs b = true) : o.check rs gs b = true :=
  Orbit.of_quick br.h.bound (normal_sound br.h.bound (br.normal _ hm)) hq

end Gruppen2048.PC.Mark
