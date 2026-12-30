module

public import Gruppen2048.PcIndexedCarry

/-!
# Abgeschlossene Bahnen mit expliziten Zeugen

Der Test `trapped` sucht zu jeder Maskenmenge und jeder Wirkung ein Ziel in
der Tabelle. Hier wird diese Suche durch eine mitgelieferte Zeugentabelle
ersetzt: `routes[i][j]` belegt den Übergang der `i`-ten Maskenmenge unter
der `j`-ten Wirkung. Alle Listen werden strukturell und im Gleichschritt
durchlaufen; bei abweichenden Längen schlägt der Test fehl.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Prüft für eine feste Maskenmenge `s` jede Wirkung mit ihrem Zeugen. -/
def trappedRow (s : Lines) (ts : List Lines) :
    List (List (ℕ × ℕ)) → List Dest → Bool
  | [], [] => true
  | a :: as, d :: ds => carryAt a s ts d && trappedRow s ts as ds
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Prüft jede Maskenmenge der Restliste mit ihrer Zeugenzeile.
Die vollständige Zieltabelle `ts` bleibt dabei unverändert. -/
def trappedRows (vs : List ℕ) (as : LineTable) (ts : List Lines) :
    List Lines → List (List Dest) → Bool
  | [], [] => true
  | s :: ss, r :: routes =>
    (s.all (vs.contains ·) && trappedRow s ts as r) && trappedRows vs as ts ss routes
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Variante von `trapped`, die jeden Übergang an einem expliziten Zeugen prüft. -/
def trappedAt (vs : List ℕ) (as : LineTable) (ts : List Lines) (bs : List ℕ)
    (routes : List (List Dest)) : Bool :=
  ts.any (fun s => s.all ((combos bs).tail.contains ·)) &&
    trappedRows vs as ts ts routes

/-- Eine gültige Zeugenzeile liefert zu jeder Wirkung ein Ziel in der Tabelle. -/
theorem trappedRow_sound (s : Lines) (ts : List Lines) :
    ∀ (as : List (List (ℕ × ℕ))) (ds : List Dest), trappedRow s ts as ds = true →
      as.all (fun a => ts.any (carries a s)) = true
  | [], [], _ => rfl
  | a :: as, d :: ds, h => by
    simp only [trappedRow, Bool.and_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨carryAt_sound h.1, trappedRow_sound s ts as ds h.2⟩
  | [], _ :: _, h => by simp [trappedRow] at h
  | _ :: _, [], h => by simp [trappedRow] at h

/-- Gültige Zeugenzeilen liefern die Abgeschlossenheit für die ganze Restliste. -/
theorem trappedRows_sound (vs : List ℕ) (as : LineTable) (ts : List Lines) :
    ∀ (ss : List Lines) (routes : List (List Dest)),
      trappedRows vs as ts ss routes = true →
      ss.all (fun s => s.all (vs.contains ·) &&
        as.all fun a => ts.any (carries a s)) = true
  | [], [], _ => rfl
  | s :: ss, r :: routes, h => by
    simp only [trappedRows, Bool.and_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨⟨h.1.1, trappedRow_sound s ts as r h.1.2⟩,
      trappedRows_sound vs as ts ss routes h.2⟩
  | [], _ :: _, h => by simp [trappedRows] at h
  | _ :: _, [], h => by simp [trappedRows] at h

/-- Der Test mit Zeugen ist korrekt: Er impliziert den ursprünglichen Test. -/
theorem trappedAt_sound {vs : List ℕ} {as : LineTable} {ts : List Lines}
    {bs : List ℕ} {routes : List (List Dest)}
    (h : trappedAt vs as ts bs routes = true) : trapped vs as ts bs = true := by
  simp only [trappedAt, Bool.and_eq_true] at h
  simp only [trapped, Bool.and_eq_true]
  exact ⟨h.1, trappedRows_sound vs as ts ts routes h.2⟩

end Gruppen2048.PC.Mark
