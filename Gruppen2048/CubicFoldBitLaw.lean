module

public import Gruppen2048.CubicFoldRead

/-! Die Spalte des Tensorgesetzes für einen einzigen besetzten
Monomplatz. Die Berechnung verwendet nur Bits und natürliche Zahlen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d : ℕ}

def singleAt (p : ℕ × ℕ) (u i j : ℕ) := if p = (i,j) then u else 0

def mixedAt (p : ℕ × ℕ) (u i j : ℕ) :=
  if i < j then singleAt p u i j else if j < i then singleAt p u j i else 0

def bitLaw (d : ℕ) (p : ℕ × ℕ) (u : ℕ) (t : Test) : Bool :=
  let i := t.1
  let j := t.2.1
  let k := t.2.2
  if i = j ∧ i < d ∧ k < d then
    let v := mixedAt p u i k
    v.testBit d ^^ (v.testBit i ^^ (singleAt p u i i).testBit k)
  else if i < j ∧ j < k ∧ k < d then
    (mixedAt p u i j).testBit k ^^
      ((mixedAt p u i k).testBit j ^^ (mixedAt p u j k).testBit i)
  else false

def scalarBit (b : Bool) : F := if b then 1 else 0

theorem scalarBit_xor (b c : Bool) :
    scalarBit (b ^^ c) = scalarBit b + scalarBit c := by
  cases b <;> cases c <;> decide

theorem bitLaw_single {p : ℕ × ℕ} {u : ℕ} {a : ArrayQ d}
    (h : ∀ (i j : Fin d) (hij : i ≤ j),
      unpack (d+1) (singleAt p u i.val j.val) = targetMap d (a ⟨(i,j),hij⟩))
    (i j : Fin d) :
    unpack (d+1) (mixedAt p u i.val j.val) = targetMap d (mixed a i j) := by
  unfold mixedAt mixed
  by_cases hij : i < j
  · rw [ite_eq_left (show i.val < j.val from hij),dite_eq_left hij]
    exact h i j hij.le
  rw [ite_eq_right (show ¬i.val < j.val from hij),dite_eq_right hij]
  by_cases hji : j < i
  · rw [ite_eq_left (show j.val < i.val from hji),dite_eq_left hji]
    exact h j i hji.le
  rw [ite_eq_right (show ¬j.val < i.val from hji),dite_eq_right hji,unpack_zero,map_zero]

theorem low_bit {u : ℕ} {b : Target d}
    (h : unpack (d+1) u = targetMap d b) (i : Fin d) :
    scalarBit (u.testBit i.val) = b.1 (unit i) :=
  (congrFun h i.castSucc).trans (targetMap_lo b i)

theorem high_bit {u : ℕ} {b : Target d} (h : unpack (d+1) u = targetMap d b) :
    scalarBit (u.testBit d) = b.2 :=
  (congrFun h (Fin.last d)).trans (targetMap_hi b)

theorem bitLaw_eq {p : ℕ × ℕ} {u : ℕ} {a : ArrayQ d}
    (h : ∀ (i j : Fin d) (hij : i ≤ j),
      unpack (d+1) (singleAt p u i.val j.val) = targetMap d (a ⟨(i,j),hij⟩))
    (t : Test) : scalarBit (bitLaw d p u t) = lawRow d t (lawMap d a) := by
  unfold bitLaw lawRow
  dsimp only
  split
  · rename_i ht
    let i : Fin d := ⟨t.1,ht.2.1⟩
    let k : Fin d := ⟨t.2.2,ht.2.2⟩
    rw [scalarBit_xor,scalarBit_xor,high_bit (bitLaw_single h i k),
      low_bit (bitLaw_single h i k) i,low_bit (h i i le_rfl) k]
    rfl
  · split
    · rename_i ht
      let i : Fin d := ⟨t.1,lt_trans ht.1 (lt_trans ht.2.1 ht.2.2)⟩
      let j : Fin d := ⟨t.2.1,lt_trans ht.2.1 ht.2.2⟩
      let k : Fin d := ⟨t.2.2,ht.2.2⟩
      rw [scalarBit_xor,scalarBit_xor,low_bit (bitLaw_single h i j) k,
        low_bit (bitLaw_single h i k) j,low_bit (bitLaw_single h j k) i]
      rfl
    · rfl

theorem bitLaw_ok {m : ℕ} {ps : Places} (hp : GoodPlaces d m ps) (ts : List Test)
    (p : Fin m) {b : Target d} {u : ℕ} (hu : unpack (d+1) u = targetMap d b)
    (a : ArrayQ d) (ha : ∀ t, a t = if t = placesEquiv hp p then b else 0) :
    unpack ts.length (pack (bitLaw d ps[p.val]! u) ts) = readLaw d ts (lawMap d a) := by
  funext l
  rw [unpack,pack_bit _ l.isLt]
  refine bitLaw_eq (a := a) ?_ ts[l.val]!
  intro i j hij
  rw [singleAt,places_get hp p,ha]
  have he : ((placesEquiv hp p).val.1.val,(placesEquiv hp p).val.2.val) = (i.val,j.val) ↔
      (⟨(i,j),hij⟩ : Pair d) = placesEquiv hp p := by
    constructor
    · intro he
      exact Subtype.ext (Prod.ext (Fin.ext (Prod.mk.inj he).1.symm)
        (Fin.ext (Prod.mk.inj he).2.symm))
    · intro he
      rw [← he]
  simp only [he]
  split
  · exact hu
  · rw [unpack_zero,map_zero]

end Gruppen2048.Binary.Third.Pairing.Fold
