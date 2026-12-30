module

public import Gruppen2048.PcFrameTable

/-! Anzahl der Fixvektoren außerhalb einer Koordinatenhyperebene. Erhält eine
Bitmatrix die Koordinate `i`, so ist die Anzahl der Fixvektoren mit `x i ≠ 0`
eine Differenz zweier Zweierpotenzen mit berechenbaren Rängen. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Vektoren, deren Koordinate `i` nicht verschwindet. -/
abbrev Slice {d : ℕ} (i : Fin d) := {x : Vec d // x i ≠ 0}

/-- Addiert in der Spalte `i` den Einheitsvektor zur Koordinate `i`. -/
def clearRow (i : ℕ) (cs : List ℕ) := (List.range cs.length).map fun j => cs[j]! ^^^ (if i = j then 2^i else 0)

/-- Berechenbare Anzahl der Fixvektoren mit nicht verschwindender Koordinate `i`. -/
def sliceTerm (d i : ℕ) (cs : List ℕ) := 2 ^ (d - bitRank (diffCols d cs)) - 2 ^ (d - bitRank (diffCols d (clearRow i cs)))

/-! ### Spalten der abgeänderten Matrix -/

/-- Die Anzahl der Spalten bleibt erhalten. -/
theorem clearRow_length (i : ℕ) (cs : List ℕ) :
    (clearRow i cs).length = cs.length := by
  unfold clearRow
  rw [List.length_map, List.length_range]

/-- Die Schranke an die Spalten bleibt erhalten. -/
theorem clearRow_lt {d : ℕ} (i : Fin d) {cs : List ℕ} (hl : cs.length = d)
    (hb : ∀ a ∈ cs, a < 2 ^ d) : ∀ a ∈ clearRow i.val cs, a < 2 ^ d := by
  have hc : ∀ j : Fin d,
      cs[j.val]! ^^^ (if i.val = j.val then 2 ^ i.val else 0) < 2 ^ d := by
    intro j
    apply Nat.xor_lt_two_pow (entry_lt hl hb j)
    split
    · exact two_pow_fin_lt i
    · exact Nat.two_pow_pos _
  unfold clearRow
  rw [hl]
  exact map_range_lt
    (f := fun j => cs[j]! ^^^ (if i.val = j then 2 ^ i.val else 0)) hc

/-- Die einzelnen Spalten der abgeänderten Matrix. -/
theorem clearRow_entry {d : ℕ} {cs : List ℕ} (hl : cs.length = d) (i j : Fin d) :
    (clearRow i.val cs)[j.val]! =
      cs[j.val]! ^^^ (if i.val = j.val then 2 ^ i.val else 0) := by
  unfold clearRow
  rw [hl]
  exact entry_map_range
    (fun k => cs[k]! ^^^ (if i.val = k then 2 ^ i.val else 0)) j

/-! ### Die Projektion auf eine Koordinatenachse -/

/-- Die Diagonalkoordinate eines Einheitsvektors ist eins. -/
theorem sliceUnit_same {d : ℕ} (i : Fin d) : (unit i : Vec d) i = 1 := by
  simp [unit]

/-- Die übrigen Koordinaten eines Einheitsvektors sind null. -/
theorem sliceUnit_other {d : ℕ} {i j : Fin d} (h : i ≠ j) :
    (unit j : Vec d) i = 0 := by
  simp [unit, Ne.symm h]

/-- Die lineare Projektion `x ↦ x i • unit i`. -/
def sliceRowMap {d : ℕ} (i : Fin d) : Vec d →ₗ[F] Vec d where
  toFun x := x i • unit i
  map_add' x y := by simp [add_smul]
  map_smul' a x := by simp [mul_smul]

theorem sliceRowMap_apply {d : ℕ} (i : Fin d) (x : Vec d) :
    sliceRowMap i x = x i • unit i := rfl

/-- Die Projektion auf Einheitsvektoren in gepackter Form. -/
theorem sliceRowMap_unit {d : ℕ} (i j : Fin d) :
    sliceRowMap i (unit j) =
      unpack d (if i.val = j.val then 2 ^ i.val else 0) := by
  rw [sliceRowMap_apply]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, unpack_pow, sliceUnit_same, one_smul]
  · have hv : ¬ i.val = j.val := fun e => h (Fin.ext e)
    rw [ite_eq_right hv, unpack_zero, sliceUnit_other h, zero_smul]

/-! ### Die abgeänderte Abbildung und ihre Fixvektoren -/

/-- `clearRow` addiert die Projektion auf die Achse `i`. -/
theorem bitMap_clearRow {d : ℕ} {cs : List ℕ} (hl : cs.length = d) (i : Fin d) :
    bitMap d (clearRow i.val cs) = bitMap d cs + sliceRowMap i := by
  apply linearMap_ext_unit
  intro j
  rw [LinearMap.add_apply, bitMap_unit, bitMap_unit, clearRow_entry hl i j,
    unpack_xor, sliceRowMap_unit]

/-- Punktweise Fassung von `bitMap_clearRow`. -/
theorem bitMap_clearRow_apply {d : ℕ} {cs : List ℕ} (hl : cs.length = d)
    (i : Fin d) (x : Vec d) :
    bitMap d (clearRow i.val cs) x = bitMap d cs x + x i • unit i := by
  rw [bitMap_clearRow hl i, LinearMap.add_apply, sliceRowMap_apply]

/-- Die Fixvektoren der abgeänderten Abbildung sind genau die Fixvektoren der
ursprünglichen Abbildung mit verschwindender Koordinate `i`. -/
theorem fixed_clearRow_iff {d : ℕ} {cs : List ℕ} (hl : cs.length = d) (i : Fin d)
    (hi : ∀ x : Vec d, (bitMap d cs x) i = x i) (x : Vec d) :
    bitMap d (clearRow i.val cs) x = x ↔ bitMap d cs x = x ∧ x i = 0 := by
  rw [bitMap_clearRow_apply hl i x]
  constructor
  · intro h
    have hc : x i = 0 := by
      have h1 : (bitMap d cs x) i + x i * (unit i : Vec d) i = x i := congrFun h i
      rw [hi x, sliceUnit_same, mul_one] at h1
      exact scalar_left_zero _ _ h1
    rw [hc, zero_smul, add_zero] at h
    exact ⟨h, hc⟩
  · rintro ⟨h, hc⟩
    rw [h, hc, zero_smul, add_zero]

/-! ### Die Rangformel -/

/-- Anzahl der Fixvektoren mit nicht verschwindender Koordinate `i`. -/
theorem slice_rank {d : ℕ} (i : Fin d) {cs : List ℕ} (hv : matrixValid d cs = true)
    (hi : ∀ x : Vec d, (bitMap d cs x) i = x i) :
    Nat.card {x : Slice i // bitMap d cs x.val = x.val} = sliceTerm d i.val cs := by
  obtain ⟨hl, hb⟩ := matrixValid_spec hv
  -- Beide Anzahlen von Fixvektoren sind durch Ränge gegeben.
  have hT : Nat.card {x : Vec d // bitMap d cs x = x} =
      2 ^ (d - bitRank (diffCols d cs)) :=
    fixedVectors_bitMap hl hb
  have hC : Nat.card {x : Vec d // bitMap d (clearRow i.val cs) x = x} =
      2 ^ (d - bitRank (diffCols d (clearRow i.val cs))) :=
    fixedVectors_bitMap ((clearRow_length i.val cs).trans hl) (clearRow_lt i hl hb)
  -- Zerlegung der Fixvektoren nach der Koordinate `i`.
  have hs : Nat.card {x : {x : Vec d // bitMap d cs x = x} // x.val i = 0}
      + Nat.card {x : {x : Vec d // bitMap d cs x = x} // ¬ x.val i = 0}
        = Nat.card {x : Vec d // bitMap d cs x = x} :=
    card_split (α := {x : Vec d // bitMap d cs x = x}) (fun x => x.val i = 0)
  have e1 : {x : {x : Vec d // bitMap d cs x = x} // x.val i = 0} ≃
      {x : Vec d // bitMap d (clearRow i.val cs) x = x} :=
    { toFun := fun x => ⟨x.val.val,
        (fixed_clearRow_iff hl i hi x.val.val).mpr ⟨x.val.property, x.property⟩⟩
      invFun := fun x =>
        ⟨⟨x.val, ((fixed_clearRow_iff hl i hi x.val).mp x.property).1⟩,
          ((fixed_clearRow_iff hl i hi x.val).mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e2 : {x : {x : Vec d // bitMap d cs x = x} // ¬ x.val i = 0} ≃
      {x : Slice i // bitMap d cs x.val = x.val} :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e1, Nat.card_congr e2, hC, hT] at hs
  have key : ∀ a b c : ℕ, a + b = c → b = c - a := by
    intro a b c h
    omega
  unfold sliceTerm
  exact key _ _ _ hs

end Gruppen2048.PC.Plane
