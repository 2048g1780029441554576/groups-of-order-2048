module

public import Gruppen2048.PcLayerReady

/-!
# Normalwörter bei einer Erweiterung um zwei Bits

Zwei Erweiterungen desselben Codes um je ein Bit trennen gemeinsam die
Normalwörter einer Erweiterung um zwei Bits. Die erste Präsentation bestimmt
alle Bits bis auf das höchste, die zweite bestimmt das höchste Bit.
-/

@[expose] public section

namespace Gruppen2048.PC


/-- Gleiche Wortwerte in einer Präsentation bedeuten gleiche Reste der
Bitwörter modulo der Gruppenordnung. -/
theorem Presents.two_words_mod_eq {G : Type} [Group G] {rs : Code} {xs : List G}
    (hp : Presents rs xs) {a b : ℕ} (h : word xs a = word xs b) :
    a % 2 ^ rs.length = b % 2 ^ rs.length := by
  have hl : xs.length = rs.length := Relations.length hp.rels
  apply hp.unique (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [← hl, word_mod, word_mod]
  exact h

/-- Ein trivialer vorderster Erzeuger verschiebt nur das Bitwort. -/
theorem two_words_one_cons {G : Type} [Group G] (xs : List G) (m : ℕ) :
    word ((1 : G) :: xs) m = word xs (m >>> 1) := by
  change (if m.testBit 0 then word xs (m >>> 1) * 1 else word xs (m >>> 1)) = _
  split <;> simp only [mul_one]

/-- Der Wert eines Worts in einem einzigen Erzeuger hängt nur vom
untersten Bit ab. -/
theorem two_words_single {G : Type} [Group G] (t : G) (k : ℕ) :
    word [t] k = if k % 2 = 1 then t else 1 := by
  change (if k.testBit 0 then (1 : G) * t else 1) = _
  rw [one_mul, Nat.testBit_zero]
  by_cases h : k % 2 = 1 <;> simp [h]

/-- Ein nichttrivialer Erzeuger erkennt das unterste Bit. -/
theorem two_words_single_inj {G : Type} [Group G] {t : G} (ht : t ≠ 1) {m k : ℕ}
    (h : word [t] m = word [t] k) : m % 2 = k % 2 := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [hm, hk]
  · rw [two_words_single t m, two_words_single t k, hm, hk] at h
    have h' : t = 1 := by simpa using h.symm
    exact absurd h' ht
  · rw [two_words_single t m, two_words_single t k, hm, hk] at h
    have h' : t = 1 := by simpa using h
    exact absurd h' ht
  · rw [hm, hk]

/-- In einer Präsentation eines gehobenen Codes hat das Anfangsstück der
Erzeugerliste die Länge des ursprünglichen Codes. -/
theorem Presents.two_words_length {G : Type} [Group G] {rs : Code} {u : ℕ}
    {xs : List G} {z : G} (hp : Presents (liftCode rs u) (xs ++ [z])) :
    xs.length = rs.length := by
  have h := Relations.length hp.rels
  rw [liftCode_length, List.length_append] at h
  simp only [List.length_cons, List.length_nil] at h
  omega

/-- Der letzte Erzeuger einer Präsentation eines gehobenen Codes ist
nichttrivial. -/
theorem Presents.two_words_last_ne_one {H : Type} [Group H] {rs : Code} {v : ℕ}
    {ys : List H} {t : H} (hq : Presents (liftCode rs v) (ys ++ [t])) : t ≠ 1 := by
  intro ht
  have hys : ys.length = rs.length := hq.two_words_length
  rw [ht] at hq
  -- Andernfalls hätten die Bitwörter 2^n und 0 denselben Wert.
  have hw : word (ys ++ [(1 : H)]) (2 ^ rs.length) = word (ys ++ [(1 : H)]) 0 := by
    rw [Mark.word_snoc_one, Mark.word_snoc_one, ← word_mod ys (2 ^ rs.length), hys, Nat.mod_self]
  have h := hq.two_words_mod_eq hw
  have hpos : 0 < 2 ^ rs.length := Nat.two_pow_pos rs.length
  rw [liftCode_length, pow_succ, Nat.zero_mod] at h
  have h3 : 2 ^ rs.length % (2 ^ rs.length * 2) = 2 ^ rs.length :=
    Nat.mod_eq_of_lt (by omega)
  rw [h3] at h
  omega

/-- Zwei Bitwörter einer Erweiterung um zwei Bits stimmen überein, wenn ihre
Werte in beiden Erweiterungen um ein Bit übereinstimmen. -/
theorem two_words_eq {G H : Type} [Group G] [Group H] {rs : Code} {u v : ℕ}
    {xs : List G} {ys : List H} {z : G} {t : H}
    (hp : Presents (liftCode rs u) (xs ++ [z]))
    (hq : Presents (liftCode rs v) (ys ++ [t]))
    {a b : ℕ} (ha : a < 2 ^ (rs.length + 2)) (hb : b < 2 ^ (rs.length + 2))
    (h1 : word (xs ++ [z, 1]) a = word (xs ++ [z, 1]) b)
    (h2 : word (ys ++ [1, t]) a = word (ys ++ [1, t]) b) : a = b := by
  have hys : ys.length = rs.length := hq.two_words_length
  have ht : t ≠ 1 := hq.two_words_last_ne_one
  -- Die erste Präsentation bestimmt die unteren n+1 Bits.
  have hm : a % 2 ^ (rs.length + 1) = b % 2 ^ (rs.length + 1) := by
    have hx : xs ++ [z, 1] = (xs ++ [z]) ++ [1] := by simp
    rw [hx, Mark.word_snoc_one, Mark.word_snoc_one] at h1
    have h := hp.two_words_mod_eq h1
    rwa [liftCode_length] at h
  -- Insbesondere stimmen die unteren n Bits überein.
  have hlow : a % 2 ^ rs.length = b % 2 ^ rs.length := by
    have hd : 2 ^ rs.length ∣ 2 ^ (rs.length + 1) := pow_dvd_pow 2 (Nat.le_succ _)
    rw [← Nat.mod_mod_of_dvd a hd, ← Nat.mod_mod_of_dvd b hd, hm]
  have hw : word ys a = word ys b := by
    rw [← word_mod ys a, ← word_mod ys b, hys, hlow]
  -- Nach dem Kürzen bleibt in der zweiten Gruppe nur das höchste Bit.
  rw [word_append ys [1, t] a, word_append ys [1, t] b, hw] at h2
  have h3 := mul_right_cancel h2
  rw [two_words_one_cons [t] (a >>> ys.length),
    two_words_one_cons [t] (b >>> ys.length), hys] at h3
  have h4 := two_words_single_inj ht h3
  rw [← Nat.shiftRight_add, ← Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h4
  have hpow : 2 ^ (rs.length + 2) = 2 ^ (rs.length + 1) * 2 :=
    pow_succ 2 (rs.length + 1)
  rw [hpow] at ha hb
  have ha' : a / 2 ^ (rs.length + 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hb' : b / 2 ^ (rs.length + 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h4
  -- Quotient und Rest legen das Bitwort fest.
  rw [← Nat.div_add_mod a (2 ^ (rs.length + 1)),
    ← Nat.div_add_mod b (2 ^ (rs.length + 1)), h4, hm]

end Gruppen2048.PC
