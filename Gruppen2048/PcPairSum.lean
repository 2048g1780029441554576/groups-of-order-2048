module

public import Gruppen2048.PcPairQuotient
public import Gruppen2048.PcFibreMasks

/-!
# Summen simultaner Modelle für zwei Markierungen

Ein `PairModel` ist eine zentrale Erweiterung, die über zwei Markierungen
derselben Gruppe `H` gleichzeitig zwei vorgegebene Masken realisiert. Für
eine endliche Familie solcher Modelle bilden wir das Faserprodukt über `H`.
Beide Markierungen heben sich in dieses Faserprodukt, und zwar bezüglich
derselben Koordinaten des Kerns. Der Quotient nach einer Hyperebene des
Kerns realisiert daher auf beiden Seiten die XOR-Summe über dieselbe
Auswahl von Koordinaten.

Für zwei Modelle folgt, dass die realisierbaren Maskenpaare unter
gleichzeitigem XOR abgeschlossen sind.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Eine endliche Familie simultaner Modelle liefert für jede nichtleere
Auswahl ohne Wiederholungen ein simultanes Modell der beiden Maskensummen. -/
theorem PairModel.family {H : Type} [Group H] {rs : Code} {xs ys : List H}
    {ι : Type} [Finite ι] {b c : ι → ℕ}
    (h : ∀ i, PairModel rs xs ys (b i) (c i))
    (hp : Presents rs xs) (hq : Presents rs ys) (hb : Bounded rs)
    (t : List ι) (hn : t.Nodup) (ht : t ≠ []) :
    PairModel rs xs ys (maskSum b t) (maskSum c t) := by
  -- Auswahl der Gruppen, Projektionen und Hebungen für alle Indizes.
  unfold PairModel at h
  choose G iG π ws vs z hw hm hz hv hm' using h
  -- Das Faserprodukt ist als Untergruppe eines endlichen Produkts endlich.
  have : Finite H := hp.finite
  have : ∀ i, Finite (G i) := fun i => (hw i).finite
  have : Finite (Fibre.bundle π) :=
    Finite.of_injective
      (fun p : Fibre.bundle π => (p : H × (∀ i, G i))) Subtype.val_injective
  -- Beide Markierungen werden bezüglich derselben Kernkoordinaten gelesen.
  obtain ⟨hs, _, hne, hall, hc, us, hus, hr⟩ :=
    Fibre.exists_masks (π := π) (ys := ws) (b := b) (z := z) hp hb hw hm hz
  obtain ⟨_, _, _, _, _, us', hus', hr'⟩ :=
    Fibre.exists_masks (π := π) (ys := vs) (b := c) (z := z) hq hb hv hm' hz
  exact readsMasks.quotient_pair hp hq hb (Fibre.base_surjective hs)
    hus hus' hc hr hr' hne hall t hn ht

/-- Die simultan realisierbaren Maskenpaare sind unter komponentenweisem
XOR abgeschlossen. -/
theorem PairModel.add {H : Type} [Group H] {rs : Code} {xs ys : List H} {a b c d : ℕ}
    (h : PairModel rs xs ys a c) (h' : PairModel rs xs ys b d)
    (hp : Presents rs xs) (hq : Presents rs ys) (hb : Bounded rs) :
    PairModel rs xs ys (a ^^^ b) (c ^^^ d) := by
  -- Die beiden Modelle bilden eine über `Bool` indizierte Familie.
  have hf : ∀ i : Bool,
      PairModel rs xs ys ((fun j : Bool => cond j a b) i)
        ((fun j : Bool => cond j c d) i) := by
    intro i
    cases i with
    | false => exact h'
    | true => exact h
  have hsum := PairModel.family (b := fun j : Bool => cond j a b)
    (c := fun j : Bool => cond j c d) hf hp hq hb
    [true, false] (by decide) (by simp)
  simpa [maskSum] using hsum

end Gruppen2048.PC
