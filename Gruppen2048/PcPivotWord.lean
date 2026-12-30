module

public import Gruppen2048.PcMarkWords

/-!
# Das nächste Pivotwort

Zwei Präsentationen desselben Codes, deren Erzeugerlisten auf den ersten `i`
Stellen übereinstimmen, haben dieselben Wortwerte unterhalb von `2 ^ i`.
Daher wird der nächste Erzeuger der zweiten Liste in der ersten Liste durch ein
Bitwort `v` mit `2 ^ i ≤ v` dargestellt.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark


/-! ### Wortwerte und gemeinsame Anfangsstücke -/

/-- Auswertung eines Bitworts an einer nichtleeren Liste. -/
theorem wordConsEq {G : Type} [Group G] (x : G) (xs : List G) (n : ℕ) :
    word (x :: xs) n =
      if n.testBit 0 then word xs (n >>> 1) * x else word xs (n >>> 1) := rfl

/-- Das leere Bitwort hat den Wert eins. -/
theorem wordZeroEq {G : Type} [Group G] (xs : List G) : word xs 0 = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [wordConsEq x xs 0]
    simp [ih]

/-- Bitwörter unterhalb von `2 ^ i` hängen nur von den ersten `i`
Erzeugern ab. -/
theorem wordPrefix {G : Type} [Group G] {xs ys : List G} {i v : ℕ}
    (he : xs.take i = ys.take i) (hv : v < 2 ^ i) : word xs v = word ys v := by
  induction i generalizing xs ys v with
  | zero =>
    have h0 : v = 0 := by
      rw [pow_zero] at hv
      omega
    rw [h0, wordZeroEq xs, wordZeroEq ys]
  | succ i ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp at he
    | cons x xs =>
      cases ys with
      | nil => simp at he
      | cons y ys =>
        simp only [List.take_succ_cons, List.cons.injEq] at he
        obtain ⟨hxy, ht⟩ := he
        -- Nach dem Abspalten des ersten Bits bleibt ein Wort unterhalb von `2 ^ i`
        have hs : v >>> 1 < 2 ^ i := by
          have h2 : (2 : ℕ) ^ (i + 1) = 2 ^ i * 2 := pow_succ 2 i
          rw [h2] at hv
          rw [Nat.shiftRight_eq_div_pow, pow_one]
          omega
        rw [wordConsEq x xs v, wordConsEq y ys v, ih ht hs, hxy]

/-! ### Eindeutigkeit und Pivotwort -/

/-- In einer Präsentation sind Normalwörter durch ihren Wert bestimmt. -/
theorem wordInjective {G : Type} [Group G] {rs : Code} {xs : List G}
    (hp : Presents rs xs) {m n : ℕ} (hm : m < 2 ^ rs.length) (hn : n < 2 ^ rs.length)
    (h : word xs m = word xs n) : m = n := by
  have hf : (⟨m, hm⟩ : Fin (2 ^ rs.length)) = ⟨n, hn⟩ := by
    apply hp.bij.1
    change word xs m = word xs n
    exact h
  exact congrArg Fin.val hf

/-- Jedes Gruppenelement ist der Wert eines Normalworts. -/
theorem wordExists {G : Type} [Group G] {rs : Code} {xs : List G}
    (hp : Presents rs xs) (g : G) : ∃ v : ℕ, v < 2 ^ rs.length ∧ word xs v = g := by
  obtain ⟨⟨v, hv⟩, hw⟩ := hp.bij.2 g
  exact ⟨v, hv, hw⟩

/-- Stimmen zwei Präsentationen auf den ersten `i` Erzeugern überein, so ist
der nächste Erzeuger der zweiten Liste in der ersten durch ein Bitwort mit
`2 ^ i ≤ v` gegeben. -/
theorem nextPivot {G : Type} [Group G] {rs : Code} {xs ys : List G} {i : ℕ}
    (hx : Presents rs xs) (hy : Presents rs ys) (hi : i < rs.length)
    (he : xs.take i = ys.take i) :
    ∃ v : ℕ, 2^i ≤ v ∧ v < 2^rs.length ∧ word xs v = word ys (2^i) := by
  obtain ⟨v, hv, hw⟩ := wordExists hx (word ys (2 ^ i))
  refine ⟨v, ?_, hv, hw⟩
  by_contra hn
  have hlt : v < 2 ^ i := Nat.lt_of_not_le hn
  have hpow : 2 ^ i < 2 ^ rs.length := Nat.pow_lt_pow_right Nat.one_lt_two hi
  -- Unterhalb von `2 ^ i` liefern beide Listen denselben Wert
  have hyw : word ys v = word ys (2 ^ i) := (wordPrefix he hlt).symm.trans hw
  have hvi : v = 2 ^ i := wordInjective hy hv hpow hyw
  exact absurd hvi (Nat.ne_of_lt hlt)

end Gruppen2048.PC.Mark
