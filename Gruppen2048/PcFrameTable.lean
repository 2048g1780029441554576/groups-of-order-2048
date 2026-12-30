module

public import Gruppen2048.PcFrameRanks
public import Gruppen2048.PcFrameSum

/-! Berechenbare Rahmensummen über Listen von Bitmatrizen. Jede Matrix ist durch
die Liste ihrer gepackten Spalten gegeben. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Berechenbarer Beitrag einer einzelnen Bitmatrix zur Rahmensumme. -/
def frameTerm (d : ℕ) (cs : List ℕ) : ℕ :=
  frameCount (2 ^ (d - bitRank (diffCols d cs)))
    (2 ^ (d - bitRank (diffCols d (squareCols cs))))
    (2 ^ (d - bitRank (rotCols d cs)))

/-- Prüft, ob eine Liste genau `d` Spalten mit jeweils höchstens `d` Bits enthält. -/
def matrixValid (d : ℕ) (cs : List ℕ) : Bool :=
  decide (cs.length = d) && cs.all (fun a => decide (a < 2 ^ d))

/-- Die durch eine Liste von Bitmatrizen gegebene Familie von Endomorphismen. -/
def family (d n : ℕ) (ms : List (List ℕ)) (i : Fin n) : Vec d →ₗ[F] Vec d :=
  bitMap d ms[i.val]!

/-! ### Gültige Matrizen -/

/-- Eine gültige Matrix hat die richtige Länge und beschränkte Spalten. -/
theorem matrixValid_spec {d : ℕ} {cs : List ℕ} (h : matrixValid d cs = true) :
    cs.length = d ∧ ∀ a ∈ cs, a < 2 ^ d := by
  unfold matrixValid at h
  rw [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1, ?_⟩
  intro a ha
  exact of_decide_eq_true (List.all_eq_true.mp h.2 a ha)

/-- In einer Liste gültiger Matrizen ist jeder Eintrag gültig. -/
theorem matrixValid_entry {d : ℕ} {ms : List (List ℕ)}
    (hv : ms.all (matrixValid d) = true) {i : ℕ} (hi : i < ms.length) :
    matrixValid d ms[i]! = true := by
  have he : ms[i]! = ms[i] := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [he]
  exact List.all_eq_true.mp hv _ (List.getElem_mem hi)

/-! ### Rahmensummen -/

/-- Für eine gültige Matrix stimmt die Rahmenzahl mit dem berechenbaren Beitrag überein. -/
theorem frameCount_bitMap {d : ℕ} {cs : List ℕ} (h : matrixValid d cs = true) :
    frameCount (fixedVectors (bitMap d cs))
      (fixedVectors ((bitMap d cs).comp (bitMap d cs)))
      (rotatingVectors (bitMap d cs)) = frameTerm d cs := by
  obtain ⟨hl, hb⟩ := matrixValid_spec h
  have hr : fixedVectors (bitMap d cs) = 2 ^ (d - bitRank (diffCols d cs)) ∧
      fixedVectors ((bitMap d cs).comp (bitMap d cs)) =
        2 ^ (d - bitRank (diffCols d (squareCols cs))) ∧
      rotatingVectors (bitMap d cs) = 2 ^ (d - bitRank (rotCols d cs)) :=
    frameRanks hl hb
  unfold frameTerm
  rw [hr.1, hr.2.1, hr.2.2]

/-- Eine Summe über die Indizes einer Liste ist die Summe der abgebildeten Liste. -/
theorem sum_matrix_entries (f : List ℕ → ℕ) (ms : List (List ℕ)) :
    ∑ i : Fin ms.length, f ms[i.val]! = (ms.map f).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have h0 : (m :: ms)[0]! = m := by simp
    have hs : ∀ k : ℕ, (m :: ms)[k + 1]! = ms[k]! := by
      intro k
      simp [List.getElem!_eq_getElem?_getD]
    rw [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]
    simp only [Fin.val_zero, Fin.val_succ, h0, hs]

/-- Die Rahmensumme einer Familie gültiger Bitmatrizen ist eine berechenbare Listensumme. -/
theorem family_sum {d n : ℕ} {ms : List (List ℕ)} (hlen : ms.length = n)
    (hv : ms.all (matrixValid d) = true) :
    ∑ i : Fin n, frameCount (fixedVectors (family d n ms i))
      (fixedVectors ((family d n ms i).comp (family d n ms i)))
      (rotatingVectors (family d n ms i)) = (ms.map (frameTerm d)).sum := by
  subst hlen
  rw [← sum_matrix_entries (frameTerm d) ms]
  apply Finset.sum_congr rfl
  intro i _
  exact frameCount_bitMap (matrixValid_entry hv i.isLt)

/-! ### Verkettung -/

/-- Die Spalten einer Verkettung entstehen durch Anwenden der äußeren Matrix
auf die Spalten der inneren. -/
theorem compose_cols {d : ℕ} {us vs : List ℕ} (hu : us.length = d)
    (hv : vs.length = d) :
    (bitMap d us).comp (bitMap d vs) = bitMap d (vs.map (applyBits us)) := by
  apply linearMap_ext_unit
  intro i
  have hi : i.val < vs.length := by
    rw [hv]
    exact i.isLt
  rw [LinearMap.comp_apply, bitMap_unit, bitMap_unit,
    entry_map (applyBits us) hi, bitMap_unpack hu]

end Gruppen2048.PC.Plane
