module

public import Gruppen2048.CubicLineLaw
public import Mathlib.Tactic.LinearCombination

/-!
# Verschwinden bei gemischten Tensoren mit ebenem Träger

Eine Lösung `t` des Tensorgesetzes habe die Gestalt
`t x = f x • (l,1) + h x • (g,1)` mit verschiedenen Linearformen `l` und `g`.
Dann verschwindet `f` überall dort, wo `l` den Wert eins hat, und `h` überall
dort, wo `g` den Wert eins hat. Eine quadratische Voraussetzung an `f` und `h`
wird nicht benötigt; auch `t 0 = 0` folgt bereits aus dem Tensorgesetz.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-! ## Skalare Hilfsaussagen -/

/-- Verdoppeln ergibt im Primkörper null. -/
theorem mixed_twice (a : F) : a + a = 0 := by
  rcases scalar_cases a with ha | ha
  · subst ha
    exact add_zero 0
  · subst ha
    first
      | rfl
      | decide

/-- Verdoppeln ergibt auch für Vektoren null. -/
theorem mixed_add_self (x : Vec d) : x + x = 0 :=
  funext fun i => mixed_twice (x i)

/-- Nimmt ein Skalar zugleich die Werte null und eins an, so ist alles null. -/
theorem mixed_collapse (a u : F) (h0 : u = 0) (h1 : u = 1) : a = 0 := by
  linear_combination a * h0 - a * h1

/-- Zwei Gleichungen mit verschiedenen Koeffizienten erzwingen `a = b = 0`. -/
theorem mixed_scalar (a b u v : F) (huv : u ≠ v) (h1 : a + b = 0)
    (h2 : a * u + b * v = 0) : a = 0 ∧ b = 0 := by
  rcases scalar_cases u with hu | hu
  · rcases scalar_cases v with hv | hv
    · exact absurd (hu.trans hv.symm) huv
    · have hb : b = 0 := by
        linear_combination h2 - a * hu - b * hv
      have ha : a = 0 := by
        linear_combination h1 - hb
      exact ⟨ha, hb⟩
  · rcases scalar_cases v with hv | hv
    · have ha : a = 0 := by
        linear_combination h2 - a * hu - b * hv
      have hb : b = 0 := by
        linear_combination h1 - ha
      exact ⟨ha, hb⟩
    · exact absurd (hu.trans hv.symm) huv

/-- Verschiedene Linearformen unterscheiden sich an einem Vektor. -/
theorem mixed_separate (l g : Covec d) (hne : l ≠ g) : ∃ y, l y ≠ g y :=
  Classical.byContradiction fun hc =>
    hne (LinearMap.ext fun y =>
      Classical.byContradiction fun hy => hc ⟨y, hy⟩)

/-! ## Allgemeine Folgerungen aus dem Tensorgesetz -/

/-- Das vollständig ausgeschriebene Tensorgesetz. -/
theorem mixed_law (t : TensorFn d) (ht : tensorLaw t) (x y : Vec d) :
    ((t (x + y)).2 - (t x).2 - (t y).2) +
      (((t (x + y)).1 x - (t x).1 x - (t y).1 x) + (t x).1 y) = 0 :=
  ht x y

/-- Die skalare Komponente verschwindet im Nullpunkt. -/
theorem mixed_zero_snd (t : TensorFn d) (ht : tensorLaw t) :
    (t 0).2 = 0 := by
  have e := mixed_law t ht 0 0
  rw [add_zero (0 : Vec d)] at e
  linear_combination -e

/-- Die erste Komponente verschwindet im Nullpunkt. -/
theorem mixed_zero_fst (t : TensorFn d) (ht : tensorLaw t) (x : Vec d) :
    (t 0).1 x = 0 := by
  have e := mixed_law t ht x 0
  rw [add_zero x] at e
  have hs : (t 0).2 = 0 := mixed_zero_snd t ht
  have hb : (t x).1 0 = 0 := map_zero _
  linear_combination -e - hs + hb

/-- Jede Lösung des Tensorgesetzes verschwindet im Nullpunkt. -/
theorem mixed_zero (t : TensorFn d) (ht : tensorLaw t) : t 0 = 0 :=
  Prod.ext (LinearMap.ext fun x => mixed_zero_fst t ht x) (mixed_zero_snd t ht)

/-- Auf der Diagonalen verschwindet die erste Komponente. -/
theorem mixed_diag (t : TensorFn d) (ht : tensorLaw t) (x : Vec d) :
    (t x).1 x = 0 := by
  have e := mixed_law t ht x x
  rw [mixed_add_self x] at e
  have hs : (t 0).2 = 0 := mixed_zero_snd t ht
  have hu : (t 0).1 x = 0 := mixed_zero_fst t ht x
  linear_combination hs + hu - e - mixed_twice ((t x).2)

/-- Stimmt die Auswertung bei `x` stets mit der skalaren Komponente überein,
so heben sich die Polarterme auf, und die Linearform zu `x` ist null. -/
theorem mixed_cancel (t : TensorFn d) (ht : tensorLaw t) (x : Vec d)
    (hx : ∀ z, (t z).1 x = (t z).2) (y : Vec d) : (t x).1 y = 0 := by
  have e := mixed_law t ht x y
  have e1 := hx (x + y)
  have e2 := hx x
  have e3 := hx y
  linear_combination e - e1 + e2 + e3 -
    mixed_twice ((t (x + y)).2 - (t x).2 - (t y).2)

/-! ## Tensoren mit ebenem Träger -/

/-- Ausgewertete erste Komponente eines gemischten Tensors. -/
theorem mixed_fst (l g : Covec d) (f h : Vec d → F) (t : TensorFn d)
    (htf : ∀ x, (t x).1 = (f x) • l + (h x) • g) (x y : Vec d) :
    (t x).1 y = f x * l y + h x * g y :=
  congrArg (fun q : Covec d => q y) (htf x)

/-- Beide Koeffizientenfunktionen verschwinden im Nullpunkt. -/
theorem mixed_coeff_zero (l g : Covec d) (hne : l ≠ g)
    (f h : Vec d → F) (t : TensorFn d) (ht : tensorLaw t)
    (htf : ∀ x, (t x).1 = (f x) • l + (h x) • g)
    (hts : ∀ x, (t x).2 = f x + h x) : f 0 = 0 ∧ h 0 = 0 := by
  obtain ⟨y, hy⟩ := mixed_separate l g hne
  have h1 : f 0 + h 0 = 0 := (hts 0).symm.trans (mixed_zero_snd t ht)
  have h2 : f 0 * l y + h 0 * g y = 0 :=
    (mixed_fst l g f h t htf 0 y).symm.trans (mixed_zero_fst t ht y)
  exact mixed_scalar (f 0) (h 0) (l y) (g y) hy h1 h2

/-- Haben beide Linearformen bei `x` den Wert eins, so verschwinden dort
beide Koeffizienten. -/
theorem mixed_both (l g : Covec d) (hne : l ≠ g)
    (f h : Vec d → F) (t : TensorFn d) (ht : tensorLaw t)
    (htf : ∀ x, (t x).1 = (f x) • l + (h x) • g)
    (hts : ∀ x, (t x).2 = f x + h x) (x : Vec d)
    (hl : l x = 1) (hg : g x = 1) : f x = 0 ∧ h x = 0 := by
  obtain ⟨y, hy⟩ := mixed_separate l g hne
  have hz : ∀ z, (t z).1 x = (t z).2 := by
    intro z
    have e1 := mixed_fst l g f h t htf z x
    have e2 := hts z
    linear_combination e1 + f z * hl + h z * hg - e2
  have hd : f x * l x + h x * g x = 0 :=
    (mixed_fst l g f h t htf x x).symm.trans (mixed_diag t ht x)
  have h1 : f x + h x = 0 := by
    linear_combination hd - f x * hl - h x * hg
  have h2 : f x * l y + h x * g y = 0 :=
    (mixed_fst l g f h t htf x y).symm.trans (mixed_cancel t ht x hz y)
  exact mixed_scalar (f x) (h x) (l y) (g y) hy h1 h2

/-- Hauptaussage: Der Koeffizient zu `l` verschwindet auf `l = 1`, und der
Koeffizient zu `g` verschwindet auf `g = 1`. -/
theorem mixed_vanish (l g : Covec d) (hne : l ≠ g)
    (f h : Vec d → F) (t : TensorFn d) (ht : tensorLaw t)
    (htf : ∀ x, (t x).1 = (f x) • l + (h x) • g)
    (hts : ∀ x, (t x).2 = f x + h x) (x : Vec d) :
    (l x = 1 → f x = 0) ∧ (g x = 1 → h x = 0) := by
  have hd : f x * l x + h x * g x = 0 :=
    (mixed_fst l g f h t htf x x).symm.trans (mixed_diag t ht x)
  constructor
  · intro hl
    rcases scalar_cases (g x) with hg | hg
    · linear_combination hd - f x * hl - h x * hg
    · exact (mixed_both l g hne f h t ht htf hts x hl hg).1
  · intro hg
    rcases scalar_cases (l x) with hl | hl
    · linear_combination hd - f x * hl - h x * hg
    · exact (mixed_both l g hne f h t ht htf hts x hl hg).2

end Gruppen2048.Binary.Third
