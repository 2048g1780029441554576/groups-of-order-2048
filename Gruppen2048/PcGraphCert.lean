module

public import Gruppen2048.PcGraphRows
public import Gruppen2048.PcMaskSpan

/-!
# Zertifikate für Graphen

Die Bedingung `GraphData` wird auf endliche Prüfungen von Bitmasken
zurückgeführt. Eine Paritätsmaske bezeugt, dass die Zeilensummen eines
Graphen nicht unter denen eines zweiten Graphen liegen.
-/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Plane

/-! ### Hoher Anteil entpackter Zahlen -/

/-- Die hohen Koordinaten einer entpackten Zahl sind ihre Bits ab Stelle drei. -/
theorem high_unpack_apply (n : ℕ) (j : Fin 5) :
    high (unpack 8 n) j = if n.testBit (3 + j.val) = true then (1 : F) else 0 := by
  rfl

/-- Eine Zahl unter 256 hat genau dann ein gesetztes hohes Bit, wenn sie
mindestens acht ist. -/
theorem exists_high_bit : ∀ i : Fin 256,
    (∃ j : Fin 5, i.val.testBit (3 + j.val) = true) ↔ 8 ≤ i.val := by
  decide +kernel

/-- Der hohe Anteil verschwindet genau für die Zahlen unter acht. -/
theorem high_unpack (i : Fin 256) : high (unpack 8 i.val) ≠ 0 ↔ 8 ≤ i.val := by
  refine Iff.trans ?_ (exists_high_bit i)
  constructor
  · intro h
    by_contra hn
    apply h
    funext j
    have hj : ¬ (i.val.testBit (3 + j.val) = true) := fun e => hn ⟨j, e⟩
    have e : high (unpack 8 i.val) j = 0 := by
      rw [high_unpack_apply]
      exact ite_eq_right hj
    exact e
  · rintro ⟨j, hj⟩
    intro h
    have h1 : high (unpack 8 i.val) j = 0 := congrFun h j
    rw [high_unpack_apply, ite_eq_left hj] at h1
    exact scalar_one_ne h1

/-! ### Prüfbare Form der Graphdaten -/

/-- Rang, Schranken und eine vollständige Indexliste liefern `GraphData`. -/
theorem GraphData.of_check {bs vs is : List ℕ} (hl : bs.length = 8)
    (hb : ∀ a ∈ bs, a < 2 ^ 21) (hr : bitRank bs = 8)
    (hi : ∀ i ∈ is, 8 ≤ i ∧ i < 256)
    (he : is.map (applyBits bs) = vs)
    (hall : ∀ i : Fin 256, 8 ≤ i.val → i.val ∈ is) :
    GraphData bs vs := by
  refine ⟨hl, encode_injective (d := 8) (m := 21) hl hb hr, ?_⟩
  intro a
  rw [← he, List.mem_map]
  constructor
  · rintro ⟨n, hn, hna⟩
    obtain ⟨h1, h2⟩ := hi n hn
    refine ⟨unpack 8 n, (high_unpack ⟨n, h2⟩).mpr h1, ?_⟩
    rw [encode_apply hl]
    exact hna
  · rintro ⟨z, hz, hza⟩
    obtain ⟨n, hn, hnz⟩ := exists_unpack_lt z
    have hn' : n < 256 := by
      simpa using hn
    have hh : high (unpack 8 n) ≠ 0 := by
      rw [hnz]
      exact hz
    refine ⟨n, hall ⟨n, hn'⟩ ((high_unpack ⟨n, hn'⟩).mp hh), ?_⟩
    rw [← encode_apply hl n, hnz]
    exact hza

/-! ### Paritätszeugen -/

/-- Verschwindet die Parität auf `vs`, aber nicht auf den möglichen Spalten `j`,
so liegt kein Graph über `bs` in einem Graphen über `cs`. -/
theorem not_subset_parity {bs cs vs : List ℕ} (hl : bs.length = 8)
    (hc : GraphData cs vs) (r : ℕ) (j : Fin 5)
    (hzero : ∀ a ∈ vs, parity (r &&& a) = false)
    (hone : ∀ i : Fin 256, high (unpack 8 i.val) = unit j →
      parity (r &&& applyBits bs i.val) = true)
    (x y : Param) :
    ¬ (∀ a ∈ (combos (rowBits bs x.val)).tail,
      a ∈ (combos (rowBits cs y.val)).tail) := by
  intro hsub
  -- Die Spalte j wird als Zahl unter 256 geschrieben.
  obtain ⟨n, hn, hnx⟩ := exists_unpack_lt (col x.val j)
  have hn' : n < 256 := by
    simpa using hn
  have he : encode bs (evalG x.val (unit j)) = applyBits bs n := by
    rw [evalG_unit, ← hnx, encode_apply hl]
  have hmem : applyBits bs n ∈ (combos (rowBits bs x.val)).tail :=
    (row_mem hl x.val _).mpr ⟨unit j, cover_unit_ne_zero j, he⟩
  obtain ⟨_, hg⟩ := hc.good y
  have hvs : applyBits bs n ∈ vs := hg _ (hsub _ hmem)
  have hh : high (unpack 8 n) = unit j := by
    rw [hnx]
    exact high_col x j
  have h1 : parity (r &&& applyBits bs n) = true := hone ⟨n, hn'⟩ hh
  rw [hzero _ hvs] at h1
  exact Bool.false_ne_true h1

/-- Ist der hohe Anteil ein Einheitsvektor, so ist genau ein hohes Bit gesetzt. -/
theorem testBit_of_high_eq_unit {n : ℕ} {j : Fin 5}
    (h : high (unpack 8 n) = unit j) (l : Fin 5) :
    n.testBit (3 + l.val) = decide (l = j) := by
  have hv : high (unpack 8 n) l = (unit j : Vec 5) l := congrFun h l
  rw [high_unpack_apply, unit_apply_ite] at hv
  by_cases hlj : l = j
  · rw [ite_eq_left hlj] at hv
    rw [decide_eq_true hlj]
    by_contra hb
    rw [ite_eq_right hb] at hv
    exact scalar_one_ne hv.symm
  · rw [ite_eq_right hlj] at hv
    rw [decide_eq_false hlj]
    apply Bool.eq_false_iff.mpr
    intro hb
    rw [ite_eq_left hb] at hv
    exact scalar_one_ne hv

/-- Fassung des Paritätszeugen, deren Voraussetzung nur Bits vergleicht. -/
theorem not_subset_parity_bits {bs cs vs : List ℕ} (hl : bs.length = 8)
    (hc : GraphData cs vs) (r : ℕ) (j : Fin 5)
    (hzero : ∀ a ∈ vs, parity (r &&& a) = false)
    (hone : ∀ i : Fin 256,
      (∀ l : Fin 5, i.val.testBit (3 + l.val) = decide (l = j)) →
      parity (r &&& applyBits bs i.val) = true)
    (x y : Param) :
    ¬ (∀ a ∈ (combos (rowBits bs x.val)).tail,
      a ∈ (combos (rowBits cs y.val)).tail) :=
  not_subset_parity hl hc r j hzero
    (fun i hi => hone i (testBit_of_high_eq_unit hi)) x y

end Gruppen2048.PC.Graph
