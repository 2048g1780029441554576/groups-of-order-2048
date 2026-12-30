module

public import Gruppen2048.LayerSwitchPartition
public import Gruppen2048.LayerBigPacket
public import Mathlib.Data.List.Forall2

/-! Die Reihenfolge der Rahmen folgt aus dem Aufbau des Buchs. Die
einzelnen Seiten werden als Listen von unteren und oberen Wörtern
verglichen, ohne den Beweis für jeden Rahmen erneut auszuwerten. -/

@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Switch.Deck

open Third Third.Pairing Third.Wide Third.Support Orb Root Big
variable {r n d e h m t : ℕ} {s : Family (r+n) e} {cs : List (List ℕ)} {M : List PQ}
  {l : Rays} {ms : Masks e (r+n)} {ts : Fin t → Sample} {q : Vec (r+n) → Vec e}
  {ps : Places} {hp : GoodPlaces (r+n) m ps} {z : Setup r n e t} {hz : z.Ok m ps}

abbrev Card := Wire × Cap
def relation {s : Family d e} (hc : Table2 (crossMap s) cs)
    (a : Frame d e h 1) (c : Card) : Prop :=
  ∃ (hw : c.1.lower d e h cs = true) (hu : c.2.ok d e h 1 cs c.1 = true),
    a = (Entry.read hc c.1 c.2 hw hu).model

def cards (x : Item) := x.caps.map fun u => (x.w,u)

theorem one (ctx : Context s cs M ms ts q) (x : Item)
    (hx : x.check t h 1 cs M ms l = true) :
    List.Forall₂ (relation ctx.cross)
      (List.ofFn (Root.piece ctx x (l := l) (h := h) (k := 1) hx).a) (cards x) := by
  have hc := (Bool.and_eq_true_iff.mp hx).1
  have hw := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
  have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2
  rw [List.forall₂_iff_get]
  refine ⟨?_,?_⟩
  · rw [List.length_ofFn]
    change (x.caps.map Cap.w).length = (cards x).length
    simp [cards]
  · intro i hi hj
    have hu : i < x.caps.length := by simpa [cards] using hj
    simp only [cards,List.get_eq_getElem,List.getElem_map,List.getElem_ofFn]
    exact ⟨hw,hv _ (List.getElem_mem hu),rfl⟩

theorem append {α β : Type} {R : α → β → Prop} {a b : ℕ} {f : Fin a → α} {g : Fin b → α}
    {xs ys} (hf : List.Forall₂ R (List.ofFn f) xs) (hg : List.Forall₂ R (List.ofFn g) ys) :
    List.Forall₂ R (List.ofFn (Fin.append f g)) (xs ++ ys) := by
  rw [List.ofFn_fin_append]
  exact List.rel_append hf hg

def strip (xs : List (Big.Node r n)) := xs.flatMap fun x => cards x.item

theorem block (ctx : Context s z.cs z.M z.masks z.tests (quad s))
    (sc : Scope r n s z.M) (h : ℕ) (xs : List (Big.Node r n)) (hx : goodNodes z h 1 xs = true) :
    List.Forall₂ (relation ctx.cross) (List.ofFn (collect ctx sc z.l h 1 xs hx).a) (strip xs) := by
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons x xs ih =>
    have hv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp hx).1).1).1
    exact append (one ctx x.item (h := h) (l := z.l) hv) (ih (Bool.and_eq_true_iff.mp hx).2)

def Ordered (p : Piece hp z hz h 1) (xs : List Card) :=
  ∀ hf, List.Forall₂ (relation (z.prepare hp hz hf).2.2.2.cross) (List.ofFn (p.get hf).a) xs

theorem piece (hp : GoodPlaces (r+n) m ps) (z : Setup r n e t) (hz : z.Ok m ps)
    (h : ℕ) (xs : List (Big.Node r n)) (hx : goodNodes z h 1 xs = true) :
    Ordered (pieceAt hp z hz h 1 xs hx) (strip xs) :=
  fun hf => block (z.prepare hp hz hf).2.2.2 (z.prepare hp hz hf).2.2.1 h xs hx

theorem join {p q : Piece hp z hz h 1} {xs ys : List Card}
    (hp' : Ordered p xs) (hq : Ordered q ys) : Ordered (p.join q) (xs ++ ys) :=
  fun hf => append (hp' hf) (hq hf)

theorem field_eq {a : ℕ} {ls : Book} (f : Fin a → Frame d e h 1) (hl : Listed f ls) :
    List.ofFn (field f hl).a = List.ofFn f := by
  obtain rfl : ls.length = a := hl.1
  rfl

theorem readAt {p : Piece hp z hz h 1} {xs : List Card}
    (hO : Ordered p xs) (hf : Big.Fits hp e z.x.src)
    (hc : Table2 (crossMap (z.fam hp hz)) z.cs)
    (i : Fin p.cols.length) (c : Card) (hi : i.val < xs.length) (he : xs[i.val] = c)
    (hw : c.1.lower (r+n) e h z.cs = true) (hu : c.2.ok (r+n) e h 1 z.cs c.1 = true) :
    (p.packed hf).a i = (Entry.read hc c.1 c.2 hw hu).model := by
  have hl : List.Forall₂ (relation hc) (List.ofFn (p.packed hf).a) xs := by
    unfold Piece.packed
    rw [field_eq]
    exact hO hf
  have hh := (List.forall₂_iff_get.mp hl).2 i.val (by simpa using i.isLt) hi
  simp only [List.get_eq_getElem,List.getElem_ofFn,he] at hh
  exact hh.choose_spec.choose_spec

theorem readClosed {p : Piece hp z hz h 1} {xs : List Card} {f : ℕ → ℕ} {j u : ℕ}
    (hO : Ordered p xs) (rate : Rated p f 0 j u) (big : grass z.x.src.2.1 h ≤ u)
    (hs : Sound hp e (p.closed rate big).keys)
    (hc : Table2 (crossMap (z.fam hp hz)) z.cs)
    (i : Fin (p.closed rate big).size) (c : Card) (hi : i.val < xs.length) (he : xs[i.val] = c)
    (hw : c.1.lower (r+n) e h z.cs = true) (hu : c.2.ok (r+n) e h 1 z.cs c.1 = true) :
    (p.closed rate big).frames hs i = (Entry.read hc c.1 c.2 hw hu).model :=
  readAt hO (hs.fits _ (List.mem_cons_self ..)) hc i c hi he hw hu

#print axioms readClosed
#print axioms piece
#print axioms join
#print axioms readAt
end Gruppen2048.Binary.Fourth.Layer.Switch.Deck
