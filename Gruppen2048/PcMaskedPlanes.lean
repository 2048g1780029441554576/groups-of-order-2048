module

public import Gruppen2048.PcLayerBasisCount
public import Gruppen2048.PcLayerPlaneCover

/-!
# Aufzählung der Ebenen mit einem Bitmaskentest

Die Liste `vs` der zulässigen Masken besteht oft genau aus denjenigen
Elementen eines Raumes `combos cs`, die eine feste Bitmaske `m` treffen.
Dann lässt sich die Suche nach a xor b in der Liste `vs` durch einen
einzigen Bittest ersetzen. Die Voraussetzung wird einmal mit `spansCheck`
geprüft. Da `combos cs` unter XOR abgeschlossen ist, gilt der Bittest
für alle Summen von Elementen aus `vs`.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Die Zahl a hat mindestens ein Bit mit der Bitmaske m gemeinsam. -/
def masked (m a : ℕ) : Bool := a &&& m != 0

/-- Prüft, dass `vs` in `combos cs` liegt und dort genau aus den
Elementen besteht, welche die Bitmaske m treffen. -/
def spansCheck (cs vs : List ℕ) (m : ℕ) : Bool :=
  vs.all (fun a => (combos cs).contains a) &&
    (combos cs).all (fun a => vs.contains a == masked m a)

/-- Nach erfolgreicher Prüfung liegt jede zulässige Maske im Raum. -/
theorem spansCheck_sub {cs vs : List ℕ} {m a : ℕ} (h : spansCheck cs vs m = true)
    (ha : a ∈ vs) : a ∈ combos cs := by
  have h1 : (vs.all (fun a => (combos cs).contains a) &&
      (combos cs).all (fun a => vs.contains a == masked m a)) = true := h
  rw [Bool.and_eq_true] at h1
  have h2 : (combos cs).contains a = true := List.all_eq_true.mp h1.1 a ha
  exact List.contains_iff_mem.mp h2

/-- Nach erfolgreicher Prüfung entscheidet der Bittest auf dem ganzen
Raum über die Zugehörigkeit zu `vs`. -/
theorem spansCheck_eq {cs vs : List ℕ} {m a : ℕ} (h : spansCheck cs vs m = true)
    (ha : a ∈ combos cs) : vs.contains a = masked m a := by
  have h1 : (vs.all (fun a => (combos cs).contains a) &&
      (combos cs).all (fun a => vs.contains a == masked m a)) = true := h
  rw [Bool.and_eq_true] at h1
  have h2 : (vs.contains a == masked m a) = true := List.all_eq_true.mp h1.2 a ha
  exact eq_of_beq h2

/-- Stimmen zwei Funktionen auf allen Listenelementen überein, so
stimmen auch die zusammengesetzten Listen überein. -/
theorem masked_flatMap_congr {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => simp only [List.flatMap_nil]
  | cons x l ih =>
    have hx : f x = g x := h x (List.mem_cons.mpr (Or.inl rfl))
    have hl : l.flatMap f = l.flatMap g :=
      ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
    simp only [List.flatMap_cons, hx, hl]

/-- Alle Paare a < b < a xor b aus `vs`, deren Summe den Bittest besteht. -/
def maskedPlanes (vs : List ℕ) (m : ℕ) : List (List ℕ) :=
  vs.flatMap fun a =>
    (vs.filter fun b =>
      decide (a < b) && decide (b < (a ^^^ b)) && masked m (a ^^^ b)).map
        (fun b => [a,b])

/-- Die Aufzählung mit Bittest liefert dieselbe Liste wie `planeBases`,
einschließlich der Reihenfolge. -/
theorem maskedPlanes_eq {cs vs : List ℕ} {m : ℕ} (h : spansCheck cs vs m = true) :
    maskedPlanes vs m = planeBases vs := by
  unfold maskedPlanes planeBases
  apply masked_flatMap_congr
  intro a ha
  have hf : (vs.filter fun b : ℕ =>
        decide (a < b) && decide (b < (a ^^^ b)) && masked m (a ^^^ b)) =
      (vs.filter fun b : ℕ =>
        decide (a < b) && decide (b < (a ^^^ b)) && vs.contains (a ^^^ b)) := by
    apply List.filter_congr
    intro b hb
    -- Die Summe liegt im Raum, daher ist der Bittest dort gültig.
    have he : vs.contains (a ^^^ b) = masked m (a ^^^ b) :=
      spansCheck_eq h (combos_xor (spansCheck_sub h ha) (spansCheck_sub h hb))
    show (decide (a < b) && decide (b < (a ^^^ b)) && masked m (a ^^^ b)) =
      (decide (a < b) && decide (b < (a ^^^ b)) && vs.contains (a ^^^ b))
    rw [he]
  exact congrArg (List.map (fun b : ℕ => [a,b])) hf

end Gruppen2048.PC
