module

public import Gruppen2048.PcMaskEncode
public import Gruppen2048.PcPacked

/-!
# Lineare Fortsetzung simultaner Modelle

Simultane Modelle für zwei Markierungen sind unter gleichzeitigem XOR der
beiden Masken abgeschlossen. Ist `U` eine lineare Abbildung und gibt es für
jeden Einheitsvektor ein Modell des Maskenpaares aus Vektor und Bild, so gibt
es deshalb ein solches Modell für jeden Vektor.

Am Ende steht die konkrete Fassung, in der die Modelle der Einheitsvektoren
aus der gepackten Relationsprüfung `Mark.packedCheck` stammen.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Der Körper mit zwei Elementen enthält nur null und eins. -/
theorem pairLinear_scalar : ∀ a : F, a = 0 ∨ a = 1 := by decide

/-- Addiert man ein Modell zu sich selbst, so entsteht ein Modell des
Nullpaares. -/
theorem pairModel_zero {H : Type} [Group H] {rs : Code} {xs ys : List H} {a c : ℕ}
    (hp : Presents rs xs) (hq : Presents rs ys) (hb : Bounded rs)
    (h : PairModel rs xs ys a c) : PairModel rs xs ys 0 0 := by
  have h' := PairModel.add h h hp hq hb
  simpa only [Nat.xor_self] using h'

/-- Modelle zu zwei Vektoren und ihren Bildern ergeben ein Modell zur Summe
der Vektoren und deren Bild. -/
theorem pairModel_encode_add {d : ℕ} {bs : List ℕ} (hl : bs.length = d)
    {H : Type} [Group H] {rs : Code} {xs ys : List H}
    (hp : Presents rs xs) (hq : Presents rs ys) (hb : Bounded rs)
    (U : Vec d →ₗ[F] Vec d) (x y : Vec d)
    (hx : PairModel rs xs ys (encode bs x) (encode bs (U x)))
    (hy : PairModel rs xs ys (encode bs y) (encode bs (U y))) :
    PairModel rs xs ys (encode bs (x + y)) (encode bs (U (x + y))) := by
  rw [map_add U x y, encode_add hl x y, encode_add hl (U x) (U y)]
  exact PairModel.add hx hy hp hq hb

/-- Ein Modell des Nullpaares ist ein Modell zum Nullvektor und seinem Bild. -/
theorem pairModel_encode_zero {d : ℕ} {bs : List ℕ} (hl : bs.length = d)
    {H : Type} [Group H] {rs : Code} {xs ys : List H}
    (U : Vec d →ₗ[F] Vec d) (h0 : PairModel rs xs ys 0 0) :
    PairModel rs xs ys (encode bs (0 : Vec d)) (encode bs (U (0 : Vec d))) := by
  rw [map_zero U, encode_zero bs hl]
  exact h0

/-- Fortsetzung der Modelle auf endliche Teilsummen der Basisdarstellung. -/
theorem pairModel_encode_sum {d : ℕ} {bs : List ℕ} (hl : bs.length = d)
    {H : Type} [Group H] {rs : Code} {xs ys : List H}
    (hp : Presents rs xs) (hq : Presents rs ys) (hb : Bounded rs)
    (U : Vec d →ₗ[F] Vec d) (h0 : PairModel rs xs ys 0 0)
    (h : ∀ i : Fin d,
      PairModel rs xs ys (encode bs (unit i)) (encode bs (U (unit i))))
    (x : Vec d) (s : Finset (Fin d)) :
    PairModel rs xs ys
      (encode bs (∑ i ∈ s, x i • (unit i : Vec d)))
      (encode bs (U (∑ i ∈ s, x i • (unit i : Vec d)))) := by
  refine Finset.induction_on s ?_ ?_
  · -- Die leere Summe ist der Nullvektor.
    rw [Finset.sum_empty]
    exact pairModel_encode_zero hl U h0
  · intro i t hi ih
    rw [Finset.sum_insert hi]
    refine pairModel_encode_add hl hp hq hb U _ _ ?_ ih
    -- Der neue Summand ist null oder ein Einheitsvektor.
    rcases pairLinear_scalar (x i) with ha | ha
    · rw [ha, zero_smul]
      exact pairModel_encode_zero hl U h0
    · rw [ha, one_smul]
      exact h i

/-- Simultane Modelle für alle Einheitsvektoren und ihre Bilder unter einer
linearen Abbildung liefern simultane Modelle für alle Vektoren. -/
theorem pairModel_linear {d : ℕ} {bs : List ℕ} (hl : bs.length = d) (hd : 0 < d)
    {H : Type} [Group H] {rs : Code} {xs ys : List H}
    (hp : Presents rs xs) (hq : Presents rs ys) (hb : Bounded rs)
    (U : Vec d →ₗ[F] Vec d)
    (h : ∀ i : Fin d,
      PairModel rs xs ys (encode bs (unit i)) (encode bs (U (unit i)))) :
    ∀ x : Vec d, PairModel rs xs ys (encode bs x) (encode bs (U x)) := by
  intro x
  -- Wegen 0 < d gibt es eine Basisrichtung und damit ein Modell des Nullpaares.
  have h0 : PairModel rs xs ys 0 0 := pairModel_zero hp hq hb (h ⟨0, hd⟩)
  have hs := pairModel_encode_sum hl hp hq hb U h0 h x Finset.univ
  rw [vec_units x] at hs
  exact hs

/-- Die Maskenpaare der Einheitsvektoren: links die Spalte `i` von `bs`,
rechts die Kodierung der Spalte `i` von `cs`. -/
def unitPairs (d : ℕ) (bs cs : List ℕ) : List (ℕ × ℕ) :=
  (List.range d).map (fun i => (bs[i]!, applyBits bs (cs[i]!)))

/-- Jede Basisrichtung kommt in der Liste der Maskenpaare vor. -/
theorem mem_unitPairs {d : ℕ} (bs cs : List ℕ) (i : Fin d) :
    (bs[i.val]!, applyBits bs (cs[i.val]!)) ∈ unitPairs d bs cs := by
  unfold unitPairs
  exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩

/-- Gepackte Fassung: Eine einzige Prüfung der Basisrichtungen liefert
simultane Modelle für alle Vektoren und ihre Bilder unter der Bitmatrix `cs`.
Schranken für die Spalten von `cs` werden nicht benötigt. -/
theorem packedLinear {d : ℕ} {bs : List ℕ} {H : Type} [Group H] {rs : Code}
    {xs : List H} {cs g ws : List ℕ}
    (hp : Presents rs xs) (hq : Presents rs (Mark.substW xs g)) (hb : Bounded rs)
    (hl : bs.length = d) (hd : 0 < d)
    (hn : ∀ b ∈ bs, b ∈ normalBits rs)
    (hc : Mark.packedCheck rs g ws (unitPairs d bs cs) = true) :
    ∀ x : Vec d,
      PairModel rs xs (Mark.substW xs g) (encode bs x) (encode bs (bitMap d cs x)) := by
  apply pairModel_linear hl hd hp hq hb (bitMap d cs)
  intro i
  -- Die Spalte i gehört zur Liste bs und ist daher eine normale Maske.
  have hi : i.val < bs.length := by
    rw [hl]
    exact i.isLt
  have hmem : bs[i.val]! ∈ bs := by
    rw [getElem!_pos bs i.val hi]
    exact List.getElem_mem hi
  have hm := Mark.packedCheck_models hp hq hb hc
    (bs[i.val]!, applyBits bs (cs[i.val]!)) (mem_unitPairs bs cs i)
    (hn (bs[i.val]!) hmem)
  -- Beide Kodierungen werden auf die geprüften Masken zurückgeführt.
  rw [encode_unit hl i, bitMap_unit i, encode_apply hl]
  exact hm

end Gruppen2048.PC.Plane
