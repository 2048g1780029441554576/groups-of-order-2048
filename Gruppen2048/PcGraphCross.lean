module

public import Gruppen2048.PcGraphMove
public import Gruppen2048.PcFrameCount

/-!
# Züge zwischen zwei Maskenbasen

Hier werden die Masken der Quelle durch die Spalten `bs` und die Masken des
Ziels durch die Spalten `cs` kodiert. Simultane Modelle für die Einheitsvektoren
setzen sich auch in dieser Lage linear auf alle Vektoren fort. Eine einzige
gepackte Relationsprüfung liefert deshalb einen Zug `Cross` von Graphen über
`bs` zu Graphen über `cs`.
-/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Plane

/-! ### Lineare Fortsetzung mit zwei Spaltenlisten -/

/-- Modelle zu zwei Vektoren und ihren über `cs` kodierten Bildern ergeben ein
Modell zur Summe der Vektoren und deren Bild. -/
theorem pairModel_encode_add_cross {d e : ℕ} {bs cs : List ℕ}
    (hl : bs.length = d) (hl' : cs.length = e)
    {H : Type} [Group H] {rs : Code} {xs ys : List H}
    (hp : Presents rs xs) (hq : Presents rs ys) (hb : Bounded rs)
    (U : Vec d →ₗ[F] Vec e) (x y : Vec d)
    (hx : PairModel rs xs ys (encode bs x) (encode cs (U x)))
    (hy : PairModel rs xs ys (encode bs y) (encode cs (U y))) :
    PairModel rs xs ys (encode bs (x + y)) (encode cs (U (x + y))) := by
  rw [map_add U x y, encode_add hl x y, encode_add hl' (U x) (U y)]
  exact PairModel.add hx hy hp hq hb

/-- Ein Modell des Nullpaares ist ein Modell zum Nullvektor und seinem über
`cs` kodierten Bild. -/
theorem pairModel_encode_zero_cross {d e : ℕ} {bs cs : List ℕ}
    (hl : bs.length = d) (hl' : cs.length = e)
    {H : Type} [Group H] {rs : Code} {xs ys : List H}
    (U : Vec d →ₗ[F] Vec e) (h0 : PairModel rs xs ys 0 0) :
    PairModel rs xs ys (encode bs (0 : Vec d)) (encode cs (U (0 : Vec d))) := by
  rw [map_zero U, encode_zero bs hl, encode_zero cs hl']
  exact h0

/-- Fortsetzung der Modelle auf endliche Teilsummen der Basisdarstellung bei
verschiedenen Spaltenlisten für Quelle und Ziel. -/
theorem pairModel_encode_sum_cross {d e : ℕ} {bs cs : List ℕ}
    (hl : bs.length = d) (hl' : cs.length = e)
    {H : Type} [Group H] {rs : Code} {xs ys : List H}
    (hp : Presents rs xs) (hq : Presents rs ys) (hb : Bounded rs)
    (U : Vec d →ₗ[F] Vec e) (h0 : PairModel rs xs ys 0 0)
    (h : ∀ i : Fin d,
      PairModel rs xs ys (encode bs (unit i)) (encode cs (U (unit i))))
    (x : Vec d) (s : Finset (Fin d)) :
    PairModel rs xs ys
      (encode bs (∑ i ∈ s, x i • (unit i : Vec d)))
      (encode cs (U (∑ i ∈ s, x i • (unit i : Vec d)))) := by
  refine Finset.induction_on s ?_ ?_
  · -- Die leere Summe ist der Nullvektor.
    rw [Finset.sum_empty]
    exact pairModel_encode_zero_cross hl hl' U h0
  · intro i t hi ih
    rw [Finset.sum_insert hi]
    refine pairModel_encode_add_cross hl hl' hp hq hb U _ _ ?_ ih
    -- Der neue Summand ist null oder ein Einheitsvektor.
    rcases pairLinear_scalar (x i) with ha | ha
    · rw [ha, zero_smul]
      exact pairModel_encode_zero_cross hl hl' U h0
    · rw [ha, one_smul]
      exact h i

/-- Simultane Modelle für alle Einheitsvektoren, kodiert über `bs`, und ihre
Bilder, kodiert über `cs`, liefern simultane Modelle für alle Vektoren. -/
theorem pairModel_linear_cross {d e : ℕ} {bs cs : List ℕ}
    (hl : bs.length = d) (hl' : cs.length = e) (hd : 0 < d)
    {H : Type} [Group H] {rs : Code} {xs ys : List H}
    (hp : Presents rs xs) (hq : Presents rs ys) (hb : Bounded rs)
    (U : Vec d →ₗ[F] Vec e)
    (h : ∀ i : Fin d,
      PairModel rs xs ys (encode bs (unit i)) (encode cs (U (unit i)))) :
    ∀ x : Vec d, PairModel rs xs ys (encode bs x) (encode cs (U x)) := by
  intro x
  -- Wegen 0 < d gibt es eine Basisrichtung und damit ein Modell des Nullpaares.
  have h0 : PairModel rs xs ys 0 0 := pairModel_zero hp hq hb (h ⟨0, hd⟩)
  have hs := pairModel_encode_sum_cross hl hl' hp hq hb U h0 h x Finset.univ
  rw [vec_units x] at hs
  exact hs

/-! ### Gepackte Prüfung -/

/-- Die Maskenpaare der acht Einheitsvektoren: links die Spalte `i` von `bs`,
rechts die Kodierung der Spalte `i` von `u` über die Spalten `cs`. -/
def crossPairs (bs cs u : List ℕ) : List (ℕ × ℕ) :=
  (List.range 8).map (fun i => (bs[i]!, applyBits cs (u[i]!)))

/-- Jede Basisrichtung kommt in der Liste der gekreuzten Maskenpaare vor. -/
theorem mem_crossPairs (bs cs u : List ℕ) (i : Fin 8) :
    (bs[i.val]!, applyBits cs (u[i.val]!)) ∈ crossPairs bs cs u := by
  unfold crossPairs
  exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩

/-- Gepackte Fassung mit zwei Spaltenlisten: Eine einzige Prüfung der acht
Basisrichtungen liefert simultane Modelle für alle Vektoren über `bs` und ihre
Bilder unter der Bitmatrix `u` über `cs`. -/
theorem packedLinear_cross {bs cs : List ℕ} {H : Type} [Group H] {rs : Code}
    {xs : List H} {u g ws : List ℕ}
    (hp : Presents rs xs) (hq : Presents rs (Mark.substW xs g)) (hb : Bounded rs)
    (hl : bs.length = 8) (hl' : cs.length = 8)
    (hn : ∀ b ∈ bs, b ∈ normalBits rs)
    (hc : Mark.packedCheck rs g ws (crossPairs bs cs u) = true) :
    ∀ x : Vec 8,
      PairModel rs xs (Mark.substW xs g) (encode bs x) (encode cs (bitMap 8 u x)) := by
  apply pairModel_linear_cross hl hl' (by decide) hp hq hb (bitMap 8 u)
  intro i
  -- Die Spalte i gehört zur Liste bs und ist daher eine normale Maske.
  have hi : i.val < bs.length := by
    rw [hl]
    exact i.isLt
  have hmem : bs[i.val]! ∈ bs := by
    rw [getElem!_pos bs i.val hi]
    exact List.getElem_mem hi
  have hm := Mark.packedCheck_models hp hq hb hc
    (bs[i.val]!, applyBits cs (u[i.val]!)) (mem_crossPairs bs cs u i)
    (hn (bs[i.val]!) hmem)
  -- Die Quelle wird über bs und das Bild über cs kodiert.
  rw [encode_unit hl i, bitMap_unit i, encode_apply hl']
  exact hm

/-! ### Gekreuzte Züge auf Graphen -/

/-- Die Substitution `g` führt Graphen über den Spalten `bs` in Graphen über den
Spalten `cs` über und wirkt dabei auf den Parametern durch `T`. Die
homogenisierende Koordinate bleibt fest. -/
def Cross (rs : Code) (bs cs g : List ℕ) (T : Vec 16 →ₗ[F] Vec 16) : Prop :=
  (∀ x, T x 15 = x 15) ∧ ∃ (U : Vec 8 →ₗ[F] Vec 8) (B : Vec 5 →ₗ[F] Vec 5),
    Function.Surjective B ∧ (∀ x v, U (evalG x v) = evalG (T x) (B v)) ∧
    ∀ {H : Type} [Group H] {xs : List H}, Presents rs xs →
      Presents rs (Mark.substW xs g) ∧ ∀ x : Vec 8,
        LineChange rs xs (Mark.substW xs g) (encode bs x) (encode cs (U x))

/-- Ein gekreuzter Zug erhält Präsentationen von `rs`. -/
theorem Cross.presents {rs : Code} {bs cs g : List ℕ} {T : Vec 16 →ₗ[F] Vec 16}
    (hs : Cross rs bs cs g T) {H : Type} [Group H] {xs : List H}
    (hp : Presents rs xs) : Presents rs (Mark.substW xs g) := by
  obtain ⟨_, U, B, _, _, h⟩ := hs
  exact (h hp).1

/-- Ein gekreuzter Zug überführt die Masken des Graphen zu `x` über `bs` in die
Masken des Graphen zu `T x` über `cs`. Der Wechsel `B` der Koordinaten auf dem
Graphen ist surjektiv und hängt nicht vom Parameter ab. -/
theorem Cross.lineChange {rs : Code} {bs cs g : List ℕ} {T : Vec 16 →ₗ[F] Vec 16}
    (hs : Cross rs bs cs g T) {H : Type} [Group H] {xs : List H}
    (hp : Presents rs xs) :
    ∃ B : Vec 5 →ₗ[F] Vec 5, Function.Surjective B ∧
      ∀ (x : Vec 16) (v : Vec 5),
        LineChange rs xs (Mark.substW xs g)
          (encode bs (evalG x v)) (encode cs (evalG (T x) (B v))) := by
  obtain ⟨_, U, B, hB, he, h⟩ := hs
  refine ⟨B, hB, ?_⟩
  intro x v
  rw [← he x v]
  exact (h hp).2 (evalG x v)

open Mark in
/-- Ein gekreuzter Zug entsteht aus der schnellen Prüfung der Substitution, der
gepackten Prüfung der acht Basisrichtungen und der Verträglichkeit der
Bitmatrix `u` mit den Graphen. -/
theorem Cross.of_packed {rs : Code} {bs cs g pre ws u : List ℕ}
    {T : Vec 16 →ₗ[F] Vec 16} {B : Vec 5 →ₗ[F] Vec 5}
    (hl : bs.length = 8) (hl' : cs.length = 8) (hb : Bounded rs)
    (hn : ∀ b ∈ bs, b ∈ normalBits rs)
    (hg : quickMap rs rs g pre = true)
    (hc : packedCheck rs g ws (crossPairs bs cs u) = true)
    (ht : ∀ x, T x 15 = x 15) (hs : Function.Surjective B)
    (he : ∀ x v, bitMap 8 u (evalG x v) = evalG (T x) (B v)) :
    Cross rs bs cs g T := by
  refine ⟨ht, bitMap 8 u, B, hs, he, ?_⟩
  intro H _ xs hp
  -- Die Substitution liefert wieder eine Präsentation.
  obtain ⟨hm, hcov⟩ := quickMap_sound (show Realizes rs from ⟨H, _, xs, hp⟩) hb hg
  have hq := presents_substW hp rfl hm hcov
  refine ⟨hq, ?_⟩
  intro x
  -- Das simultane Modell zu x und seinem Bild ergibt den Wechsel der Faktoren.
  obtain ⟨A, _, π, ws', vs, z, hw, hwm, hz, hv, hvm⟩ :=
    packedLinear_cross hp hq hb hl hl' hn hc x
  exact line_change_of_model π hw hwm hz hv hvm hz

end Gruppen2048.PC.Graph
