module

public import Gruppen2048.CubicRoutes

/-! Die gewichtete Masse der Rang-eins-Beiträge wird aus einer Tabelle
von Zeilenwerten berechnet. Daraus folgt eine untere Schranke für die
Anzahl der Klassen mit dem Profil `[d,k+2,1]`.

Vorausgesetzt wird, dass `CubicRoutes` die Module mit `representatives`,
`Intrinsic.lineMass` und `Intrinsic.line_lower` öffentlich weiterreicht. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Route

open Intrinsic

/-- Eine gewichtete Summe über Matrizen und Gewichte ist die Summe der
Produkte aus Gewicht und Wert. Die Längen dürfen verschieden sein, denn
beide Seiten brechen an derselben Stelle ab. -/
theorem mass_zip {α : Type*} (f : α → ℕ) (ms : List α) (ws : List ℕ) :
    ((ms.zip ws).map (fun p => p.2 * f p.1)).sum =
      ((ws.zip (ms.map f)).map (fun t => t.1 * t.2)).sum := by
  induction ms generalizing ws with
  | nil => simp
  | cons m ms ih =>
    cases ws with
    | nil => simp
    | cons w ws =>
      simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, ih ws]

/-- Stimmen alle einzeln geprüften Werte, so ist die Wertetabelle genau
das Bild der Liste. -/
theorem values_map {α : Type*} [Inhabited α] (f : α → ℕ)
    {ms : List α} {vs : List ℕ} (hl : ms.length = vs.length)
    (hc : ∀ i : Fin ms.length, f ms[i.val]! = vs[i.val]!) :
    ms.map f = vs := by
  refine List.ext_getElem (by simpa using hl) ?_
  intro i hi hj
  have hm : i < ms.length := by simpa using hi
  have h : f ms[i]! = vs[i]! := hc ⟨i, hm⟩
  rw [getElem!_pos ms i hm, getElem!_pos vs i hj] at h
  rw [List.getElem_map]
  exact h

/-- Allgemeine Form: Die gewichtete Summe hängt nur von den Gewichten und
der geprüften Wertetabelle ab. -/
theorem mass_values {α : Type*} [Inhabited α] (f : α → ℕ)
    {ms : List α} {vs : List ℕ} (ws : List ℕ) (hl : ms.length = vs.length)
    (hc : ∀ i : Fin ms.length, f ms[i.val]! = vs[i.val]!) :
    ((ms.zip ws).map (fun p => p.2 * f p.1)).sum =
      ((ws.zip vs).map (fun t => t.1 * t.2)).sum := by
  have hz := mass_zip f ms ws
  rw [values_map f hl hc] at hz
  exact hz

variable {k : ℕ}

/-- Die Masse der Vertreter ist die gewichtete Summe der Zeilenwerte. -/
theorem mass_rows (he : 0 < k+2) (d : ℕ) {ms : List (List ℕ)} {ws vs : List ℕ}
    (hl : ms.length = vs.length)
    (hc : ∀ i : Fin ms.length,
      Intrinsic.lineSum he (decode d ms[i.val]!) = vs[i.val]!) :
    Intrinsic.lineMass he (representatives d ms ws) =
      ((ws.zip vs).map (fun t => t.1 * t.2)).sum := by
  have hz := mass_values (fun m : List ℕ => Intrinsic.lineSum he (decode d m)) ws hl hc
  unfold Intrinsic.lineMass representatives
  rw [List.map_map]
  exact hz

/-- Die geprüfte Wertetabelle liefert eine untere Schranke für die Anzahl
der Klassen mit dem Profil `[d,k+2,1]`. -/
theorem mass_lower {d : ℕ} (hs : d+(k+2)+1 = 11) (hd : 4 ≤ d)
    {ms : List (List ℕ)} {ws vs : List ℕ}
    (h : ClassList (representatives d ms ws))
    (hl : ms.length = vs.length)
    (hc : ∀ i : Fin ms.length,
      Intrinsic.lineSum (e := k+2) (by omega) (decode d ms[i.val]!) = vs[i.val]!) :
    ((ws.zip vs).map (fun t => t.1 * t.2)).sum / frames d d ≤
      profileCount [d,k+2,1] := by
  have he : 0 < k+2 := by omega
  have hm := mass_rows (ws := ws) he d hl hc
  rw [← hm]
  exact Intrinsic.line_lower hs hd he h

end Gruppen2048.Binary.Third.Pairing.Route
