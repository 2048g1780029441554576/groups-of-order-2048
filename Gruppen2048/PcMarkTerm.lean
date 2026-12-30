module

public import Gruppen2048.PcMarkWords

/-!
# Geradlinige Programme in den ersten beiden Erzeugern

Ein `Term` beschreibt ein Produkt der ersten beiden Erzeuger. Er lässt sich mit
der Multiplikation jedes Codes auswerten. Liefert eine Termliste, ausgewertet im
Code `ss` an den Bitwörtern `1` und `2`, gerade die identische Bilderliste, so
bestimmen die Bilder der ersten beiden Erzeuger bereits die ganze Erzeugerliste.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Produktterme in zwei Erzeugern. -/
inductive Term where
  | x
  | y
  | mul (a b : Term)

/-- Auswertung eines Terms mit der Multiplikation des Codes `rs`, wobei die
beiden Erzeuger durch die Bitwörter `i` und `j` ersetzt werden. -/
def Term.run (rs : Code) (i j : ℕ) : Term → ℕ
  | .x => i
  | .y => j
  | .mul a b => PC.mul rs (Term.run rs i j a) (Term.run rs i j b)

/-- Bilderliste, die durch Auswertung einer Termliste entsteht. -/
def script (rs : Code) (i j : ℕ) (ts : List Term) : Images :=
  ts.map (Term.run rs i j)

/-- Die Bilderliste hat so viele Einträge wie die Termliste. -/
theorem script_length (rs : Code) (i j : ℕ) (ts : List Term) :
    (script rs i j ts).length = ts.length := by
  unfold script
  exact List.length_map _

/-! ### Auswertung in Gruppen -/

/-- Stimmen die Werte der beiden Erzeuger überein, so stimmen die Werte jedes
Terms überein, auch wenn in verschiedenen Codes gerechnet wird. -/
theorem Term.word_run {G : Type} [Group G] {rs ss : Code} {xs ys : List G}
    {i j k l : ℕ} (hr : Relations rs xs) (hs : Relations ss ys)
    (ha : word xs i = word ys k) (hb : word xs j = word ys l) (t : Term) :
    word xs (Term.run rs i j t) = word ys (Term.run ss k l t) := by
  induction t with
  | x => exact ha
  | y => exact hb
  | mul a b iha ihb =>
    change word xs (PC.mul rs (Term.run rs i j a) (Term.run rs i j b)) =
      word ys (PC.mul ss (Term.run ss k l a) (Term.run ss k l b))
    rw [Relations.word_mul hr, Relations.word_mul hs, iha, ihb]

/-- Dieselbe Termliste liefert in beiden Codes dieselben Gruppenelemente. -/
theorem substW_script {G : Type} [Group G] {rs ss : Code} {xs ys : List G}
    {i j k l : ℕ} (hr : Relations rs xs) (hs : Relations ss ys)
    (ha : word xs i = word ys k) (hb : word xs j = word ys l) (ts : List Term) :
    substW xs (script rs i j ts) = substW ys (script ss k l ts) := by
  simp only [substW, script, List.map_map]
  apply List.map_congr_left
  intro t _
  exact Term.word_run hr hs ha hb t

/-- Hauptaussage: Drückt die Termliste im Code `ss` alle Erzeuger durch die
ersten beiden aus, so rekonstruiert sie `ys` aus den Bitwörtern `i` und `j`. -/
theorem script_eq {G : Type} [Group G] {rs ss : Code} {xs ys : List G}
    {i j : ℕ} {ts : List Term} (hp : Presents rs xs) (hq : Presents ss ys)
    (ht : script ss 1 2 ts = ident ss.length)
    (ha : word xs i = word ys 1) (hb : word xs j = word ys 2) :
    substW xs (script rs i j ts) = ys := by
  rw [substW_script hp.rels hq.rels ha hb ts, ht]
  exact substW_ident hq.rels

/-- Zwei Präsentationen desselben Codes sind gleich, sobald sie in den ersten
beiden Erzeugern übereinstimmen und diese alle übrigen ausdrücken. -/
theorem eq_of_script {G : Type} [Group G] {rs : Code} {xs ys : List G}
    {ts : List Term} (hp : Presents rs xs) (hq : Presents rs ys)
    (ht : script rs 1 2 ts = ident rs.length)
    (ha : word xs 1 = word ys 1) (hb : word xs 2 = word ys 2) :
    xs = ys := by
  have h := script_eq hp hq ht ha hb
  rw [ht, substW_ident hp.rels] at h
  exact h

/-- Gehört die berechnete Bilderliste zu den Zügen, so ist `ys` von `xs` aus
in einem Schritt erreichbar. -/
theorem reach_of_script {G : Type} [Group G] {rs ss : Code} {xs ys : List G}
    {i j : ℕ} {ts : List Term} {gs : Moves}
    (hp : Presents rs xs) (hq : Presents ss ys)
    (ht : script ss 1 2 ts = ident ss.length)
    (ha : word xs i = word ys 1) (hb : word xs j = word ys 2)
    (hm : script rs i j ts ∈ gs) : Reach gs xs ys := by
  have h : Reach gs xs (substW xs (script rs i j ts)) :=
    Reach.step Reach.refl hm
  rw [script_eq hp hq ht ha hb] at h
  exact h

/-! ### Schranken -/

/-- Terme in beschränkten Bitwörtern haben beschränkte Werte. -/
theorem Term.run_lt {rs : Code} {i j : ℕ} (h : Bounded rs)
    (hi : i < 2 ^ rs.length) (hj : j < 2 ^ rs.length) (t : Term) :
    Term.run rs i j t < 2 ^ rs.length := by
  induction t with
  | x => exact hi
  | y => exact hj
  | mul a b iha ihb =>
    change PC.mul rs (Term.run rs i j a) (Term.run rs i j b) < 2 ^ rs.length
    exact Bounded.mul_lt h iha ihb

/-- Alle Einträge der berechneten Bilderliste sind beschränkt. -/
theorem script_lt {rs : Code} {i j : ℕ} (h : Bounded rs)
    (hi : i < 2 ^ rs.length) (hj : j < 2 ^ rs.length) (ts : List Term) :
    ∀ l ∈ script rs i j ts, l < 2 ^ rs.length := by
  intro l hl
  unfold script at hl
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl
  exact Term.run_lt h hi hj t

end Gruppen2048.PC.Mark
