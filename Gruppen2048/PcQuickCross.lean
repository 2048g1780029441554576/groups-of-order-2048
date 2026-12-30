module

public import Gruppen2048.PcCross
public import Gruppen2048.PcQuickBatch

/-!
# Schnelle Reduktion einer überdeckenden Liste über mehrere Eltern hinweg

Wie in `Batch.cross` wird jedes gestrichene Element auf einen verbleibenden
Vertreter abgebildet. Die Bilder und Urbilder werden jedoch mit der schnellen
Multiplikation geprüft. Dazu muss die Zielpräsentation beschränkt sein, was
`within` nachrechnet, und realisierbar, was als Voraussetzung eingeht.

Die Prüfung lässt sich in Teile zerlegen: `Batch.coverCheck` behandelt die
Vertreter und die Abdeckung, die Liste der Abbildungen kann abschnittsweise
geprüft und mit `quickCross_maps_append` zusammengesetzt werden.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Schnelle Prüfung eines einzelnen Isomorphiezeugen. -/
def Witness.quickCross (f : ℕ → Code) (reps : List ℕ) (w : Witness) : Bool :=
  reps.contains w.dst && ((f w.src).length == (f w.dst).length) &&
    within (f w.dst) && Mark.quickMap (f w.src) (f w.dst) w.images w.pre

/-- Schnelle Fassung von `Batch.cross`. -/
def Batch.quickCross (f : ℕ → Code) (ids : List ℕ) (c : Batch) : Bool :=
  c.reps.all (ids.contains ·) && c.maps.all (Witness.quickCross f c.reps) &&
    ids.all fun b => c.reps.contains b || c.maps.any (fun w => w.src == b)

/-- Alle Bedingungen von `Batch.quickCross` außer der Prüfung der Abbildungen. -/
def Batch.coverCheck (ids : List ℕ) (c : Batch) : Bool :=
  c.reps.all (ids.contains ·) &&
    ids.all fun b => c.reps.contains b || c.maps.any (fun w => w.src == b)

/-- Das Ziel eines geprüften Zeugen gehört zur Vertreterliste. -/
theorem Witness.dst_mem_of_quick {f : ℕ → Code} {reps : List ℕ} {w : Witness}
    (h : Witness.quickCross f reps w = true) : w.dst ∈ reps := by
  simp only [Witness.quickCross, Bool.and_eq_true] at h
  have hd := h.1.1.1
  simpa only [List.contains_iff_mem] using hd

/-- Ist das Ziel realisierbar, so folgt aus der schnellen die gewöhnliche Prüfung. -/
theorem Witness.cross_of_quick {f : ℕ → Code} {reps : List ℕ} {w : Witness}
    (hr : Realizes (f w.dst)) (h : Witness.quickCross f reps w = true) :
    Witness.cross f reps w = true := by
  simp only [Witness.quickCross, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hd, hl⟩, hb⟩, hq⟩ := h
  obtain ⟨hm, hc⟩ := Mark.quickMap_sound hr ((within_iff _).mp hb) hq
  simp only [Witness.cross, Bool.and_eq_true]
  exact ⟨⟨⟨hd, hl⟩, hm⟩, hc⟩

/-- Sind alle Ausgangspräsentationen realisierbar, so genügt die schnelle Prüfung. -/
theorem Batch.cross_of_quick {f : ℕ → Code} {ids : List ℕ} {c : Batch}
    (hc : c.quickCross f ids = true) (hs : ∀ r ∈ ids.map f, Realizes r) :
    c.cross f ids = true := by
  simp only [Batch.quickCross, Bool.and_eq_true] at hc
  obtain ⟨⟨hr, hm⟩, hcov⟩ := hc
  simp only [Batch.cross, Bool.and_eq_true]
  refine ⟨⟨hr, ?_⟩, hcov⟩
  rw [List.all_eq_true] at hr hm ⊢
  intro w hw
  have hq := hm w hw
  have hd := hr _ (Witness.dst_mem_of_quick hq)
  have hi : w.dst ∈ ids := by
    simpa only [List.contains_iff_mem] using hd
  exact Witness.cross_of_quick (hs _ (List.mem_map.mpr ⟨w.dst, hi, rfl⟩)) hq

/-- Zusammensetzen der Abdeckungsprüfung und der Prüfung der Abbildungen. -/
theorem Batch.quickCross_of_parts {f : ℕ → Code} {ids : List ℕ} {c : Batch}
    (hc : c.coverCheck ids = true)
    (hm : c.maps.all (Witness.quickCross f c.reps) = true) :
    c.quickCross f ids = true := by
  simp only [Batch.coverCheck, Bool.and_eq_true] at hc
  simp only [Batch.quickCross, Bool.and_eq_true]
  exact ⟨⟨hc.1, hm⟩, hc.2⟩

/-- Zwei getrennt geprüfte Abschnitte der Abbildungsliste lassen sich verketten. -/
theorem quickCross_maps_append {f : ℕ → Code} {reps : List ℕ} {xs ys : List Witness}
    (hx : xs.all (Witness.quickCross f reps) = true)
    (hy : ys.all (Witness.quickCross f reps) = true) :
    (xs ++ ys).all (Witness.quickCross f reps) = true := by
  simp only [List.all_append, hx, hy, Bool.and_self]

/-- Aufteilung einer gegebenen Abbildungsliste an der Stelle `n`. -/
theorem quickCross_maps_split {f : ℕ → Code} {reps : List ℕ} {xs : List Witness} (n : ℕ)
    (hx : (xs.take n).all (Witness.quickCross f reps) = true)
    (hy : (xs.drop n).all (Witness.quickCross f reps) = true) :
    xs.all (Witness.quickCross f reps) = true := by
  have h := quickCross_maps_append hx hy
  rwa [List.take_append_drop] at h

end Gruppen2048.PC
