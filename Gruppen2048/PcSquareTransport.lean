module

public import Gruppen2048.PcSquareLift

/-!
# Transport der Quadratabbildung

Zwei Präsentationen `rs` und `ss` derselben Gruppe seien an dieselbe elementar
abelsche Quotientengruppe der Ordnung `2 ^ d` angepasst. Dann gibt es eine
lineare Bijektion `f` der Quotientenkoordinaten, die Koordinaten bezüglich `ys`
in Koordinaten bezüglich `xs` umrechnet. Da Quadrate nur von der Klasse im
Quotienten abhängen, erhält `f` die Gleichheit von Quadraten. Dies ist eine
notwendige Bedingung für Isomorphie, die im Kern nachgerechnet werden kann.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Eine lineare Bijektion `f` der Quotientenkoordinaten, welche die durch die
Quadratabbildungen von `rs` und `ss` gegebenen Faserzerlegungen
ineinander überführt. -/
structure SquareTransport (d : ℕ) (rs ss : Code) (f : ℕ → ℕ) : Prop
    extends QuotLinear d f where
  sq : ∀ i < 2 ^ d, ∀ j < 2 ^ d,
    mul rs (f i) (f i) = mul rs (f j) (f j) ↔ mul ss i i = mul ss j j

/-! ### Hilfssätze über Quadrate von Normalwörtern -/

/-- Die Relationen einer Präsentation. -/
private theorem relations_of_presents {G : Type} [Group G] {rs : Code} {xs : List G}
    (hx : Presents rs xs) : Relations rs xs := by
  cases hx
  assumption

/-- Quotientenkoordinaten sind auch Bitwörter des gesamten Codes. -/
private theorem lt_pow_of_length_eq {a d k n : ℕ} (hn : n = d + k) (ha : a < 2 ^ d) :
    a < 2 ^ n := by
  rw [hn]
  exact lt_of_lt_of_le ha
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right d k))

/-- Das berechnete Produkt eines Bitworts mit sich selbst stellt das Quadrat
des zugehörigen Gruppenelements dar. -/
theorem word_mul_self {G : Type} [Group G] {rs : Code} {xs : List G}
    (hx : Presents rs xs) (a : ℕ) : word xs (mul rs a a) = word xs a ^ 2 := by
  rw [pow_two]
  exact Relations.word_mul (relations_of_presents hx) a a

/-- Berechnete Quadrate stimmen genau dann überein, wenn die Quadrate der
dargestellten Gruppenelemente übereinstimmen. -/
theorem mul_self_eq_iff {G : Type} [Group G] {rs : Code} {xs : List G}
    (hx : Presents rs xs) (hb : Bounded rs) {a b : ℕ}
    (ha : a < 2 ^ rs.length) (hc : b < 2 ^ rs.length) :
    mul rs a a = mul rs b b ↔ word xs a ^ 2 = word xs b ^ 2 := by
  constructor
  · intro h
    rw [← word_mul_self hx a, ← word_mul_self hx b, h]
  · intro h
    apply Mark.wordInjective hx (Bounded.mul_lt hb ha ha) (Bounded.mul_lt hb hc hc)
    rw [word_mul_self hx a, word_mul_self hx b, h]

/-! ### Hauptsatz -/

/-- Zwei angepasste Präsentationen derselben Gruppe liefern einen linearen
Koordinatenwechsel auf dem Quotienten, der die Gleichheit von Quadraten
erhält. -/
theorem square_transport {G H : Type} [Group G] [Group H] {e rs ss : Code} {d k : ℕ}
    {xs ys : List G} (π : G →* H) (hx : Presents rs xs) (hy : Presents ss ys)
    (hb : Bounded rs) (hb' : Bounded ss) (hl : rs.length = d + k) (hl' : ss.length = d + k)
    (ht : (List.range' d k).all (terminal rs) = true)
    (he : e.length = d) (hm : ∀ i < 2 ^ d, ∀ j < 2 ^ d, mul e i j = i ^^^ j)
    (hp : Presents e ((xs.take d).map π)) (hq : Presents e ((ys.take d).map π))
    (hdrop : (xs.drop d).map π = List.replicate k 1) :
    ∃ f : ℕ → ℕ, SquareTransport d rs ss f ∧ ∀ i < 2 ^ d,
      word ((xs.take d).map π) (f i) = word ((ys.take d).map π) i := by
  obtain ⟨f, hf, hw⟩ := quotient_linear hp hq he hm
  -- Unterhalb von `2 ^ d` zählen nur die ersten `d` Erzeuger
  have htake : (ys.take d).take d = ys.take d := by simp
  -- Einander entsprechende Koordinaten haben in `G` dasselbe Quadrat
  have hsq : ∀ i < 2 ^ d, word xs (f i) ^ 2 = word ys i ^ 2 := by
    intro i hi
    have heq : word ((xs.take d).map π) (f i) = π (word ys i) := by
      rw [hw i hi, word_map, Mark.wordPrefix htake hi]
    exact lift_square_eq π hx hb hl ht he hp hdrop (hf.bound i hi) heq
  refine ⟨f, { toQuotLinear := hf, sq := ?_ }, hw⟩
  intro i hi j hj
  -- Beide Seiten werden auf Quadrate in `G` zurückgeführt
  have h1 : mul rs (f i) (f i) = mul rs (f j) (f j) ↔
      word xs (f i) ^ 2 = word xs (f j) ^ 2 :=
    mul_self_eq_iff hx hb
      (lt_pow_of_length_eq hl (hf.bound i hi))
      (lt_pow_of_length_eq hl (hf.bound j hj))
  have h2 : mul ss i i = mul ss j j ↔ word ys i ^ 2 = word ys j ^ 2 :=
    mul_self_eq_iff hy hb'
      (lt_pow_of_length_eq hl' hi)
      (lt_pow_of_length_eq hl' hj)
  rw [hsq i hi, hsq j hj] at h1
  exact h1.trans h2.symm

end Gruppen2048.PC
