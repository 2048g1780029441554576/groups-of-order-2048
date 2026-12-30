module

public import Gruppen2048.ShortRules

/-! Die Auswertung eines Normalwortes endet beim höchsten gesetzten Bit.
Die zusätzliche zentrale Maske wird beim vorzeitigen Ende mitgeführt. -/
@[expose] public section

namespace Gruppen2048.PC.Mark.Slope

set_option Elab.async false
set_option maxHeartbeats 4200000

def evalUntil (empty : Bool) (f : Sym → Sym → Sym) : List Sym → Sym → Sym
  | [], a => ⟨0, a.mask⟩
  | x :: xs, a =>
    if a.base = 0 then ⟨0,a.mask⟩
    else if a.base = 1 then ⟨if empty then 0 else x.base, a.mask ^^^ x.mask⟩
    else if a.base.testBit 0 then f (evalUntil empty f xs a.tail) x
    else evalUntil empty f xs a.tail

theorem evalUntil_eq (rs : Code) (off : ℕ) :
    evalUntil rs.isEmpty (smul rs off) = seval (smul rs off) := by
  funext xs a
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [evalUntil]
    split
    next hz => exact (seval_zero_base _ _ _ hz).symm
    next hz =>
      split
      next h =>
        rw [seval, h, if_pos (by decide : (1 : ℕ).testBit 0 = true),
          seval_zero_base _ _ _ (by simp [Sym.tail,h])]
        cases rs <;> simp [smul,Sym.tail]
      next => rw [seval,ih]

def mulUntil : Code → ℕ → Sym → Sym → Sym
  | [], _, a, b => ⟨0, a.mask ^^^ b.mask⟩
  | r :: rs, off, a, b =>
    if a.base = 0 then ⟨b.base, a.mask ^^^ b.mask⟩
    else if b.base = 0 then ⟨a.base, a.mask ^^^ b.mask⟩
    else
      let f := mulUntil rs (off + (rs.length+1))
      let u := if a.base.testBit 0 then
        evalUntil rs.isEmpty f (simages r.images (off+1)) b.tail else b.tail
      let v := f a.tail u
      let w := if a.base.testBit 0 && b.base.testBit 0 then f v ⟨r.sq, 2^off⟩ else v
      Sym.cons (a.base.testBit 0 ^^ b.base.testBit 0) w

theorem mulUntil_eq (rs : Code) (off : ℕ) : mulUntil rs off = smul rs off := by
  induction rs generalizing off with
  | nil => funext a b; rfl
  | cons r rs ih =>
    funext a b
    simp only [mulUntil,smul,ih,symStep,evalUntil_eq]

def testsUntil (base : Code) : Code → ℕ → List Sym → Tests
  | r :: rs, off, x :: xs =>
    let f := mulUntil base base.length
    let eval := evalUntil base.isEmpty f xs
    let q := Sym.mk r.sq (2 ^ off)
    let imgs := simages r.images (off+1)
    let lhs := xs.map (f x)
    let rhs := imgs.map (fun v => f (eval v) x)
    (f x x, eval q) :: (lhs.zip rhs ++ testsUntil base rs (off+(rs.length+1)) xs)
  | _, _, _ => []

theorem testsUntil_eq (base rs : Code) (off : ℕ) (xs : List Sym) :
    testsUntil base rs off xs = schecks (smul base base.length) rs off xs := by
  induction rs generalizing off xs with
  | nil => rfl
  | cons r rs ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [testsUntil,schecks,mulUntil_eq,evalUntil_eq,ih]

def directCheck (rs : Code) (g ws : List ℕ) (qs : List LinePair) : Bool :=
  decide (g.length = rs.length) && g.all (fun a => decide (a < 2 ^ rs.length)) &&
    (ws.map (packedPair rs) == qs) &&
    parallelRelations (testsUntil rs rs (rs.length + liftSize rs) (simages g 0)) ws

theorem directCheck_eq (rs : Code) (g ws : List ℕ) (qs : List LinePair) :
    directCheck rs g ws qs = parallelCheck rs g ws qs := by
  rw [directCheck,parallelCheck,testsUntil_eq]

end Gruppen2048.PC.Mark.Slope

#print axioms Gruppen2048.PC.Mark.Slope.directCheck_eq
