module

public import Gruppen2048.PcMaskedPlanes
public import Gruppen2048.PcTripleCover

/-!
# Sortierte Tripel mit Maskentest

Die Aufzählung `triples3` prüft für jede Ergänzung c, ob die drei Summen
a xor c, b xor c und a xor b xor c in der Liste der zulässigen Masken
liegen. Besteht diese Liste genau aus den Kombinationen, die den Test
`masked m` erfüllen, so genügt statt der Listensuche jeweils ein
einziger Bittest. Alle drei Summen sind nämlich wieder Kombinationen,
und auf Kombinationen stimmen beide Prüfungen überein.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Ergänzungen eines Paares [a,b] wie in `triples3`, wobei die
Zugehörigkeit der Summen durch den Maskentest entschieden wird. -/
def maskedThird (vs : List ℕ) (m : ℕ) (u : List ℕ) : List (List ℕ) :=
  match u with
  | [a,b] => (vs.filter fun c => decide (b < c) && decide (c < (a ^^^ c)) &&
      decide (c < (b ^^^ c)) && decide (c < (a ^^^ b ^^^ c)) &&
      masked m (a ^^^ c) && masked m (b ^^^ c) && masked m (a ^^^ b ^^^ c)).map
        (fun c => [a,b,c])
  | _ => []

/-- Über einem sortierten Paar liefern Maskentest und Listensuche
dieselben Ergänzungen in derselben Reihenfolge. -/
theorem maskedThird_eq {cs vs : List ℕ} {m : ℕ} (h : spansCheck cs vs m = true)
    {u : List ℕ} (hu : u ∈ planeBases vs) : maskedThird vs m u = triples3 vs u := by
  obtain ⟨a,ha,b,hb,_,_,_,rfl⟩ := mem_planeBases.mp hu
  have ha' : a ∈ combos cs := spansCheck_sub h ha
  have hb' : b ∈ combos cs := spansCheck_sub h hb
  -- Die beiden Filterbedingungen stimmen auf der ganzen Liste überein.
  have hf : (vs.filter fun c => decide (b < c) && decide (c < (a ^^^ c)) &&
      decide (c < (b ^^^ c)) && decide (c < (a ^^^ b ^^^ c)) &&
      masked m (a ^^^ c) && masked m (b ^^^ c) && masked m (a ^^^ b ^^^ c)) =
      (vs.filter fun c => decide (b < c) && decide (c < (a ^^^ c)) &&
      decide (c < (b ^^^ c)) && decide (c < (a ^^^ b ^^^ c)) &&
      vs.contains (a ^^^ c) && vs.contains (b ^^^ c) && vs.contains (a ^^^ b ^^^ c)) := by
    apply List.filter_congr
    intro c hc
    have hc' : c ∈ combos cs := spansCheck_sub h hc
    have h1 : vs.contains (a ^^^ c) = masked m (a ^^^ c) :=
      spansCheck_eq h (combos_xor ha' hc')
    have h2 : vs.contains (b ^^^ c) = masked m (b ^^^ c) :=
      spansCheck_eq h (combos_xor hb' hc')
    have h3 : vs.contains (a ^^^ b ^^^ c) = masked m (a ^^^ b ^^^ c) :=
      spansCheck_eq h (combos_xor (combos_xor ha' hb') hc')
    simp only [h1, h2, h3]
  have hm := congrArg (List.map fun c : ℕ => [a,b,c]) hf
  exact hm

/-- Die Gleichheit der Ergänzungen überträgt sich auf jede Teilaufzählung
sortierter Paare, also auch auf einzelne Abschnitte eines Zertifikats. -/
theorem maskedThird_flatMap_eq {cs vs : List ℕ} {m : ℕ} (h : spansCheck cs vs m = true)
    {us : List (List ℕ)} (hu : ∀ u ∈ us, u ∈ planeBases vs) :
    us.flatMap (maskedThird vs m) = us.flatMap (triples3 vs) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.flatMap_cons, List.flatMap_cons,
      maskedThird_eq h (hu u (List.mem_cons.mpr (Or.inl rfl))),
      ih (fun v hv => hu v (List.mem_cons.mpr (Or.inr hv)))]

/-- Die vollständige Aufzählung mit Maskentests ist gleich der Liste
aller sortierten Tripel. -/
theorem maskedTriples_eq {cs vs : List ℕ} {m : ℕ} (h : spansCheck cs vs m = true) :
    (maskedPlanes vs m).flatMap (maskedThird vs m) = tripleBases vs := by
  rw [maskedPlanes_eq h]
  exact maskedThird_flatMap_eq h (fun _ hu => hu)

end Gruppen2048.PC
