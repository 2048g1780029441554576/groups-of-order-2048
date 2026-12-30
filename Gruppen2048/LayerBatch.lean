module

public import Gruppen2048.LayerEval

/-! Blockweise Kernelprüfung der übergebenen Rangsysteme einschließlich
aller Klassengewichte und Restprüfungen. Keine Behauptung über die
Vollständigkeit der als Daten übergebenen Rahmen oder Spalten. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Eval

structure Entry where
  weight : ℕ
  code : Code
  expected : ℕ

structure Block where
  order : ℕ
  entries : List Entry

def Entry.check (e : Entry) : Bool :=
  valid e.code && (value e.code == e.expected)

def Block.num (u : Block) := (u.entries.map fun e => e.weight * value e.code).sum

def Block.check (u : Block) : Bool :=
  u.entries.all Entry.check && ((u.entries.map Entry.weight).sum == u.order) &&
    (u.order != 0) && (u.num % u.order == 0)

def Block.term (u : Block) := u.num / u.order

def total (us : List Block) : ℕ := (us.map Block.term).sum

def checked (us : List Block) := us.all Block.check

end Gruppen2048.Binary.Fourth.Layer.Eval
