module

public import Gruppen2048.PcFrameFixed
public import Gruppen2048.ProbeBits
public import Gruppen2048.Bits

/-! Die Anzahlen der Fixvektoren von `T` und `T²` sowie der Vektoren im Kern
von `T² + T + 1` werden durch Ränge von Bitmatrizen ausgedrückt. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Spalten von `T + 1`. -/
def diffCols (d : ℕ) (cs : List ℕ) :=
  (List.range d).map fun i => cs[i]! ^^^ (2^i)

/-- Spalten von `T²`. -/
def squareCols (cs : List ℕ) := cs.map (applyBits cs)

/-- Spalten von `T² + T + 1`. -/
def rotCols (d : ℕ) (cs : List ℕ) :=
  (List.range d).map fun i => (applyBits cs cs[i]! ^^^ cs[i]!) ^^^ (2^i)

/-! Zugriff auf Listeneinträge und Schranken -/

theorem entry_map {l : List ℕ} (f : ℕ → ℕ) {i : ℕ} (hi : i < l.length) :
    (l.map f)[i]! = f l[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem entry_map_range {d : ℕ} (f : ℕ → ℕ) (i : Fin d) :
    ((List.range d).map f)[i.val]! = f i.val := by
  have hi : i.val < (List.range d).length := by
    rw [List.length_range]
    exact i.isLt
  have he : (List.range d)[i.val]! = i.val := by
    simp
  rw [entry_map f hi, he]

theorem entry_lt {d : ℕ} {cs : List ℕ} (hl : cs.length = d)
    (hb : ∀ a ∈ cs, a < 2 ^ d) (i : Fin d) : cs[i.val]! < 2 ^ d := by
  have hi : i.val < cs.length := by
    rw [hl]
    exact i.isLt
  have he : cs[i.val]! = cs[i.val] := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [he]
  exact hb _ (List.getElem_mem hi)

theorem two_pow_fin_lt {d : ℕ} (i : Fin d) : 2 ^ i.val < 2 ^ d :=
  Nat.pow_lt_pow_right (by decide) i.isLt

theorem map_range_lt {d : ℕ} {f : ℕ → ℕ} (h : ∀ i : Fin d, f i.val < 2 ^ d) :
    ∀ a ∈ (List.range d).map f, a < 2 ^ d := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  exact h ⟨i, List.mem_range.mp hi⟩

/-! Kerne von Endomorphismen mit bekannten Spalten -/

/-- Der Kern eines Endomorphismus mit bekannten Spalten hat `2 ^ (d - Rang)` Elemente. -/
theorem card_kernel_cols {d : ℕ} {cols : List ℕ} {f : Vec d →ₗ[F] Vec d}
    (hl : cols.length = d) (hc : ∀ x ∈ cols, x < 2 ^ d)
    (hu : ∀ i : Fin d, f (unit i) = unpack d (cols[i.val]!)) :
    Nat.card (LinearMap.ker f) = 2 ^ (d - bitRank cols) := by
  have hs := LinearMap.finrank_range_add_finrank_ker f
  have hr := bitRank_range hl hc hu
  have hv : Module.finrank F (Vec d) = d := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hk : Module.finrank F (LinearMap.ker f) = d - bitRank cols := by
    omega
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod, hk]

/-- Fassung für Spalten, die durch eine Funktion des Index gegeben sind. -/
theorem card_kernel_range {d : ℕ} {f : ℕ → ℕ} {φ : Vec d →ₗ[F] Vec d}
    (hc : ∀ i : Fin d, f i.val < 2 ^ d)
    (hu : ∀ i : Fin d, φ (unit i) = unpack d (f i.val)) :
    Nat.card (LinearMap.ker φ) = 2 ^ (d - bitRank ((List.range d).map f)) := by
  apply card_kernel_cols
  · rw [List.length_map, List.length_range]
  · exact map_range_lt hc
  · intro i
    rw [entry_map_range]
    exact hu i

/-- Die Fixvektoren von `T` bilden den Kern von `T + 1`. -/
theorem fixedVectors_eq_card_ker {d : ℕ} (T : Vec d →ₗ[F] Vec d) :
    fixedVectors T = Nat.card (LinearMap.ker (T + LinearMap.id)) := by
  have h : ∀ x : Vec d, T x = x ↔ x ∈ LinearMap.ker (T + LinearMap.id) := by
    intro x
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
    constructor
    · intro hx
      rw [hx]
      exact vec_add_self x
    · intro hx
      exact eq_of_add_eq_zero hx
  unfold fixedVectors
  exact Nat.card_congr (Equiv.subtypeEquivRight h)

/-- Die rotierenden Vektoren bilden den Kern von `T² + T + 1`. -/
theorem rotatingVectors_eq_card_ker {d : ℕ} (T : Vec d →ₗ[F] Vec d) :
    rotatingVectors T = Nat.card (LinearMap.ker (T.comp T + T + LinearMap.id)) := by
  have h : ∀ x : Vec d, T (T x) + T x + x = 0 ↔
      x ∈ LinearMap.ker (T.comp T + T + LinearMap.id) := by
    intro x
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply]
  unfold rotatingVectors
  exact Nat.card_congr (Equiv.subtypeEquivRight h)

/-! Rechnen mit `bitMap` -/

/-- Auf gepackten Vektoren wirkt `bitMap` durch `applyBits`. -/
theorem bitMap_unpack {d : ℕ} {cs : List ℕ} (hl : cs.length = d) (x : ℕ) :
    bitMap d cs (unpack d x) = unpack d (applyBits cs x) := by
  rw [unpack_applyBits hl]
  rfl

/-- Lineare Abbildungen sind durch ihre Werte auf den Einheitsvektoren bestimmt. -/
theorem linearMap_ext_unit {d : ℕ} {f g : Vec d →ₗ[F] Vec d}
    (h : ∀ i : Fin d, f (unit i) = g (unit i)) : f = g := by
  apply LinearMap.ext
  intro x
  rw [← vec_units x, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, h i]

theorem squareCols_length {d : ℕ} {cs : List ℕ} (hl : cs.length = d) :
    (squareCols cs).length = d := by
  unfold squareCols
  rw [List.length_map]
  exact hl

theorem squareCols_lt {d : ℕ} {cs : List ℕ} (hb : ∀ a ∈ cs, a < 2 ^ d) :
    ∀ a ∈ squareCols cs, a < 2 ^ d := by
  intro a ha
  unfold squareCols at ha
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
  exact applyBits_lt hb c

theorem squareCols_entry {d : ℕ} {cs : List ℕ} (hl : cs.length = d) (i : Fin d) :
    (squareCols cs)[i.val]! = applyBits cs cs[i.val]! := by
  have hi : i.val < cs.length := by
    rw [hl]
    exact i.isLt
  unfold squareCols
  exact entry_map (applyBits cs) hi

/-- Die Spalten `squareCols cs` beschreiben das Quadrat der Abbildung. -/
theorem bitMap_squareCols {d : ℕ} {cs : List ℕ} (hl : cs.length = d) :
    bitMap d (squareCols cs) = (bitMap d cs).comp (bitMap d cs) := by
  apply linearMap_ext_unit
  intro i
  rw [LinearMap.comp_apply, bitMap_unit, bitMap_unit, squareCols_entry hl,
    bitMap_unpack hl]

/-! Die Rangformeln -/

/-- Anzahl der Fixvektoren einer Bitmatrix. -/
theorem fixedVectors_bitMap {d : ℕ} {cs : List ℕ} (hl : cs.length = d)
    (hb : ∀ a ∈ cs, a < 2 ^ d) :
    fixedVectors (bitMap d cs) = 2 ^ (d - bitRank (diffCols d cs)) := by
  have hc : ∀ i : Fin d, cs[i.val]! ^^^ (2 ^ i.val) < 2 ^ d := fun i =>
    Nat.xor_lt_two_pow (entry_lt hl hb i) (two_pow_fin_lt i)
  have hu : ∀ i : Fin d, (bitMap d cs + LinearMap.id : Vec d →ₗ[F] Vec d) (unit i) =
      unpack d (cs[i.val]! ^^^ (2 ^ i.val)) := by
    intro i
    rw [LinearMap.add_apply, LinearMap.id_apply, bitMap_unit, unpack_xor, unpack_pow]
  rw [fixedVectors_eq_card_ker]
  unfold diffCols
  exact card_kernel_range (f := fun i => cs[i]! ^^^ (2 ^ i)) hc hu

/-- Anzahl der rotierenden Vektoren einer Bitmatrix. -/
theorem rotatingVectors_bitMap {d : ℕ} {cs : List ℕ} (hl : cs.length = d)
    (hb : ∀ a ∈ cs, a < 2 ^ d) :
    rotatingVectors (bitMap d cs) = 2 ^ (d - bitRank (rotCols d cs)) := by
  have hc : ∀ i : Fin d,
      (applyBits cs cs[i.val]! ^^^ cs[i.val]!) ^^^ (2 ^ i.val) < 2 ^ d := fun i =>
    Nat.xor_lt_two_pow
      (Nat.xor_lt_two_pow (applyBits_lt hb _) (entry_lt hl hb i)) (two_pow_fin_lt i)
  have hu : ∀ i : Fin d,
      ((bitMap d cs).comp (bitMap d cs) + bitMap d cs + LinearMap.id : Vec d →ₗ[F] Vec d) (unit i) =
        unpack d ((applyBits cs cs[i.val]! ^^^ cs[i.val]!) ^^^ (2 ^ i.val)) := by
    intro i
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, bitMap_unit, bitMap_unpack hl, unpack_xor, unpack_xor,
      unpack_pow]
  rw [rotatingVectors_eq_card_ker]
  unfold rotCols
  exact card_kernel_range
    (f := fun i => (applyBits cs cs[i]! ^^^ cs[i]!) ^^^ (2 ^ i)) hc hu

/-- Alle drei Anzahlen als Zweierpotenzen mit berechenbaren Rängen. -/
theorem frameRanks {d : ℕ} {cs : List ℕ} (hl : cs.length = d)
    (hb : ∀ a ∈ cs, a < 2 ^ d) :
    let T := bitMap d cs
    fixedVectors T = 2 ^ (d - bitRank (diffCols d cs)) ∧
    fixedVectors (T.comp T) = 2 ^ (d - bitRank (diffCols d (squareCols cs))) ∧
    rotatingVectors T = 2 ^ (d - bitRank (rotCols d cs)) := by
  intro T
  have hq := fixedVectors_bitMap (squareCols_length hl) (squareCols_lt hb)
  rw [bitMap_squareCols hl] at hq
  exact ⟨fixedVectors_bitMap hl hb, hq, rotatingVectors_bitMap hl hb⟩

end Gruppen2048.PC.Plane
