module

public import Gruppen2048.LayerOrbFront
public import Gruppen2048.LayerOrbExample
public import Gruppen2048.LayerOrbPattern

/-! Bestimme die aktiven Matrizen des Rahmens durch Einschränkung
der Elternliste. Das Feld zu Q wird nur einmal je E geprüft. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Pairing Third.Wide Third.Wide.Three

abbrev Heads := List (Mat × Mat)

def extend (r n : ℕ) (u : Mat) := Three.columns r n u (Third.Support.units n) 0

variable {r n e h k : ℕ} {a : Frame (r+n) e h k} {ms : Heads} {us : List Mat}

structure ParentList (r n : ℕ) {e : ℕ} (s : Family (r+n) e) (ms : Heads) : Prop where
  shape : Front (r := r) (n := n) (Third.Wide.parent s) (ms.map Prod.fst)
  supp : Supported (coords r n) s
  cols : ∀ t ∈ ms, GoodMatrix r t.1 ∧ ∀ x, bitMap e t.2 (quad s x) =
    quad s (bitMap (r+n) (extend r n t.1) x)

theorem enc_extend {x : Mat} (hx : GoodMatrix r x) :
    Encodes (block (coords r n) (mat r x) 1 0) (extend r n x) :=
  rep_columns (i := x) (u := mat r) (enc hx)

abbrev Keys (r n : ℕ) (q : Vec (r+n) → Vec e) (ms : Heads) :=
  ∀ t ∈ ms, GoodMatrix r t.1 ∧ ∀ (i : Fin (2^(r+n))) j,
    bitMap e t.2 (q (unpack (r+n) i.val)) j =
    q (unpack (r+n) (applyBits (extend r n t.1) i.val)) j

theorem parents {s : Family (r+n) e} (q : Vec (r+n) → Vec e) (hq : ∀ x, quad s x = q x)
    (hf : Front (r := r) (n := n) (Third.Wide.parent s) (ms.map Prod.fst))
    (hs : Supported (coords r n) s) (ht : Keys r n q ms) :
    ParentList r n s ms := by
  refine ⟨hf,hs,?_⟩
  intro t hh
  obtain ⟨hg,hu⟩ := ht t hh
  refine ⟨hg,?_⟩
  have he := enc_extend (n := n) hg
  intro x
  obtain ⟨i,rfl⟩ := (unpack_bijective (r+n)).surjective x
  rw [hq,hq,bitMap_eq he,← he.apply]
  exact funext (hu i)

abbrev Preserves (r n : ℕ) (a : Frame (r+n) e h k) (t : Mat × Mat)
    (w : Inputs h) (v : Inputs k) :=
  let p := bitMap (r+n) (extend r n t.1)
  let q := bitMap e t.2
  Test3 a.1 a.1 p q w ∧ Test4 a a p q w v

abbrev Select (r n : ℕ) (a : Frame (r+n) e h k) (ms : Heads) (us : List Mat)
    (w : Inputs h) (v : Inputs k) :=
  (low a.1).Basis w ∧ (high a).Basis v ∧
  (∀ t ∈ ms, Preserves r n a t w v ↔ t.1 ∈ us) ∧ ∀ x ∈ us, x ∈ ms.map Prod.fst

theorem restrict_front (ha : ParentList r n a.1.s ms) {w : Inputs h} {v : Inputs k}
    (ht : Select r n a ms us w v) : Front (r := r) (n := n) (stab a) us := by
  obtain ⟨hw,hv,ht,hs⟩ := ht
  have active (t : Mat × Mat) (hm : t ∈ ms) :
      Link a a (block (coords r n) (mat r t.1) 1 0) ↔ t.1 ∈ us := by
    obtain ⟨hg,hq⟩ := ha.cols t hm
    exact (test4 (a := a) (b := a) (bitMap_as_linear (enc_extend hg)) hq hw hv).trans (ht t hm)
  intro P
  constructor
  · intro hp
    have hl : Link a a P := hp
    have he : P ∈ Third.Wide.parent a.1.s := by
      obtain ⟨Q,_,_,hg,_,_⟩ := hl
      exact (middle_match_iff _ _ _).mpr ⟨Q,hg.quad_eq⟩
    obtain ⟨x,hx,he⟩ := (ha.shape _).mp he
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,(active t hm).mp (ha.supp.link (fun x => by rw [he,block_apply]) hl),he⟩
  · rintro ⟨x,hx,he⟩
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp (hs x hx)
    exact ha.supp.link (R := P) (fun x => by rw [he,block_apply]) ((active t hm).mpr hx)

#print axioms parents
#print axioms restrict_front

end Gruppen2048.Binary.Fourth.Layer.Orb
