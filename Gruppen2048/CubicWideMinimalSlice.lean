module

public import Gruppen2048.CubicWideMinimalRoster

/-! Split a large plane search into disjoint intervals of first codes. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Minimal

open Pairing Support Witness

def fibre (k x : ℕ) :=
  ((List.range (2^k)).filter fun y =>
    decide (0 < x) && (decide (x < y) && decide (y < x ^^^ y))).map fun y => (x,y)

def piece (u : Entry) (xs : List ℕ) :=
  ((xs.flatMap (fibre u.row.dim)).filter (test 4 (dualTables u.row.dim u.data))).length

theorem piece_append (u : Entry) (xs ys : List ℕ) :
    piece u (xs++ys) = piece u xs + piece u ys := by
  rw [piece,List.flatMap_append,List.filter_append,List.length_append]
  rfl

def prelim (u : Entry) :=
  let D := u.data
  let k := u.row.dim
  checkRow 5 15 4 tables5 u.row &&
    (shapeOk 5 5 D.cs && crossOk 5 15 places5 u.row.rs D.cs &&
      Nat.beq D.ss.length 4 && shapeOk 5 4 D.bs && compatOk 5 4 D &&
      Nat.beq (boundedRank k (D.ss ++ D.bs.flatten)) k &&
      Nat.beq (solveDim 5 tables5.s u.row.rs) k) &&
    Nat.blt 0 u.count && Nat.beq (u.orbit 5 * u.row.stab) (Moment.framesCalc 5 5)

theorem of_pieces {u : Entry} (hp : prelim u = true)
    (hc : piece u (List.range (2^u.row.dim)) = u.count) :
    Entry.valid 5 4 15 places5 tables5 u = true := by
  simp only [prelim,Bool.and_eq_true] at hp
  rw [Entry.valid,tableOk]
  have hs : (accepted 4 u.row.dim u.data).length = u.count := hc
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨hp.1.1.1,hp.1.1.2,Nat.beq_eq.mpr hs⟩,hp.1.2⟩,hp.2⟩

#print axioms of_pieces

end Gruppen2048.Binary.Third.Wide.Minimal
