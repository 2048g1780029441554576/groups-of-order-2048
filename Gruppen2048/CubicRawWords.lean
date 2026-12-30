module

public import Gruppen2048.CubicBlockBits

/-! Die gepackten Spaltenwörter `rawWord` stellen genau die abgeflachten
Bilder der Basisabbildungen `spoke i (C.symm (unit p))` unter `raw` dar.
Der erste Summand des Wortes trägt die Matrixspalte von `f` im Block `i+1`,
der zweite die Auswertung und die Spalten von `A`. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {k m d : ℕ}

/-- Bit `i` der Liste `x :: as` an der Stelle `j`: An der Stelle null steht
die Koordinate von `x`, danach folgen die Koordinaten der Spalten von `A`. -/
theorem rawWord_row (A : First k) {as : List ℕ} (ha : Encodes A as)
    (x : ℕ) (i : Fin k) (j : Fin (k+1)) :
    (if ((x :: as)[j.val]!).testBit i.val then (1 : F) else 0) =
      (Fin.cases (unpack k x i) (fun a : Fin k => A (unit a) i) j : F) := by
  cases j using Fin.cases with
  | zero =>
    change (if ((x :: as)[0]!).testBit i.val then (1 : F) else 0) = _
    rw [List.getElem!_cons_zero]
    exact (flattenAux_cases_zero (unpack k x i)
      (fun a : Fin k => A (unit a) i)).symm
  | succ a =>
    change (if ((x :: as)[a.val+1]!).testBit i.val then (1 : F) else 0) = _
    rw [List.getElem!_cons_succ]
    have h1 : unpack k (as[a.val]!) i = A (unit a) i :=
      (congrFun (ha.2.2 a) i).symm
    exact h1.trans (flattenAux_cases_succ (unpack k x i)
      (fun b : Fin k => A (unit b) i) a).symm

/-- Das gespreizte Quellwort trägt seine Einträge genau an den
Blockanfängen. -/
theorem rawWord_source (A : First k) {as : List ℕ} (ha : Encodes A as)
    (x : ℕ) (i : Fin k) (j : Fin (k+1)) (z : Fin m) :
    unpack ((k+1)*m) (sourceWord k m as x i.val) (finProdFinEquiv (j,z)) =
      if z.val = 0 then
        (Fin.cases (unpack k x i) (fun a : Fin k => A (unit a) i) j : F)
      else 0 := by
  have hl : j.val < (x :: as).length := by
    rw [List.length_cons, ha.1]
    exact j.isLt
  -- Bits des gepackten Wortes
  have hp : (pack (fun c : ℕ => c.testBit i.val) (x :: as)).testBit j.val =
      ((x :: as)[j.val]!).testBit i.val :=
    pack_bit (fun c : ℕ => c.testBit i.val) hl
  -- Bits des gespreizten Wortes
  have hs := spread_bit (m := m) (k := k+1)
    (pack (fun c : ℕ => c.testBit i.val) (x :: as)) j.val z.val j.isLt z.isLt
  rw [hp] at hs
  have hv : (finProdFinEquiv (j,z)).val = z.val + m*j.val :=
    finProdFinEquiv_apply_val _
  change (if (spread m (k+1)
      (pack (fun c : ℕ => c.testBit i.val) (x :: as))).testBit
        (finProdFinEquiv (j,z)).val then (1 : F) else 0) = _
  rw [hv, hs]
  by_cases hz : z.val = 0
  · rw [decide_eq_true hz, Bool.true_and, ite_eq_left hz]
    exact rawWord_row A ha x i j
  · rw [decide_eq_false hz, Bool.false_and, ite_eq_right hz]
    rfl

/-- Die verschobene Matrixspalte von `f` liegt genau im Block `i+1`. -/
theorem rawWord_shift (C : V ≃ₗ[F] Vec m) (f : V →ₗ[F] V) {fs : List ℕ}
    (hf : Represents C f fs) (i : Fin k) (p : Fin m)
    (j : Fin (k+1)) (z : Fin m) :
    unpack ((k+1)*m) (fs[p.val]! <<< ((i.val+1)*m)) (finProdFinEquiv (j,z)) =
      if i.succ = j then C (f (C.symm (unit p))) z else 0 := by
  have hp : p.val < fs.length := by
    rw [hf.1]
    exact p.isLt
  have hx : fs[p.val]! < 2 ^ m := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hp]
    exact hf.2.1 (fs[p.val]) (List.getElem_mem hp)
  have h := shift_block (k := k+1) hx i.succ j z
  have he : C (f (C.symm (unit p))) z = unpack m (fs[p.val]!) z :=
    congrFun (hf.2.2 p) z
  rw [he]
  exact h

/-- Das Wort `rawWord` ist die Bitdarstellung des abgeflachten Bildes
der Basisabbildung `spoke i (C.symm (unit p))`. -/
theorem raw_word (C : V ≃ₗ[F] Vec m) (f : V →ₗ[F] V) (A : First k)
    {fs as : List ℕ} (hf : Represents C f fs) (ha : Encodes A as)
    (x : ℕ) (i : Fin k) (p : Fin m) :
    unpack ((k+1)*m) (rawWord m fs i.val p.val (sourceWord k m as x i.val)) =
      flatten C k (raw f A (0 : Vec 0 →ₗ[F] Vec k) (unpack k x)
        (spoke i (C.symm (unit p)))) := by
  funext n
  obtain ⟨⟨j,z⟩, rfl⟩ := finProdFinEquiv.surjective n
  -- Beitrag der Matrixspalte von f
  have h1 := rawWord_shift C f hf i p j z
  -- Beitrag der Auswertung und der Spalten von A
  have h2 : unpack ((k+1)*m) (sourceWord k m as x i.val <<< p.val)
      (finProdFinEquiv (j,z)) =
      if p = z then
        (Fin.cases (unpack k x i) (fun a : Fin k => A (unit a) i) j : F)
      else 0 :=
    shift_spread (k := k+1)
      (fun l : Fin (k+1) =>
        (Fin.cases (unpack k x i) (fun a : Fin k => A (unit a) i) l : F))
      (fun l y => rawWord_source A ha x i l y) p j z
  refine Eq.trans ?_ (flatten_raw C f A (unpack k x) i p j z).symm
  change unpack ((k+1)*m)
    ((fs[p.val]! <<< ((i.val+1)*m)) ^^^ (sourceWord k m as x i.val <<< p.val))
    (finProdFinEquiv (j,z)) = _
  rw [unpack_xor, Pi.add_apply, h1, h2]

end Gruppen2048.Binary.Third.Pairing
