module

public import Gruppen2048.PcPositionMask
public import Gruppen2048.Pc2231BaseTools

/-!
# Schneller Wachstumstest für eine ganze letzte Schicht

Für jede Position der letzten Schicht beschreibt `positionMask` diejenigen
Relationsbits, die verschwinden müssen, damit die Hebung des Erzeugers
zentral bleibt und Quadrat eins hat. Die Vereinigung dieser Masken über
alle k Positionen ergibt eine einzige Schichtmaske. Eine Erweiterung
verlängert die Reihe genau dann, wenn ihre Bits diese Schichtmaske treffen.
Der Test benötigt also nur noch eine Und-Verknüpfung je Bitmaske.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Vereinigung der Positionsmasken der letzten k Erzeuger. -/
def layerMask (n k : ℕ) (rs : Code) :=
  ((List.range k).map fun j => positionMask rs (n+j)).foldr Nat.lor 0

/-- Wachstumstest durch einen einzigen Schnitt mit der Schichtmaske. -/
def fastLayer (n k : ℕ) (rs : Code) (a : ℕ) : Bool := a &&& layerMask n k rs != 0

/-- Eine Zahl ist genau dann null, wenn alle ihre Bits verschwinden. -/
theorem layer_eq_zero_iff_testBit (m : ℕ) : m = 0 ↔ ∀ i, m.testBit i = false := by
  constructor
  · intro h i
    rw [h]
    exact Nat.zero_testBit i
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [h i, Nat.zero_testBit]

/-- Der Schnitt mit einer Vereinigung ist genau dann leer, wenn beide
einzelnen Schnitte leer sind. -/
theorem layer_and_lor_eq_zero (a x y : ℕ) :
    a &&& (x ||| y) = 0 ↔ a &&& x = 0 ∧ a &&& y = 0 := by
  have hB : ∀ p q r : Bool,
      (p && (q || r)) = false ↔ (p && q) = false ∧ (p && r) = false := by
    intro p q r
    cases p <;> cases q <;> cases r <;> simp
  constructor
  · intro h
    have hbit : ∀ i, (a.testBit i && (x.testBit i || y.testBit i)) = false := by
      intro i
      have hi := (layer_eq_zero_iff_testBit _).mp h i
      rw [Nat.testBit_and, Nat.testBit_or] at hi
      exact hi
    constructor
    · apply (layer_eq_zero_iff_testBit _).mpr
      intro i
      rw [Nat.testBit_and]
      exact ((hB _ _ _).mp (hbit i)).1
    · apply (layer_eq_zero_iff_testBit _).mpr
      intro i
      rw [Nat.testBit_and]
      exact ((hB _ _ _).mp (hbit i)).2
  · intro h
    apply (layer_eq_zero_iff_testBit _).mpr
    intro i
    have h1 := (layer_eq_zero_iff_testBit _).mp h.1 i
    have h2 := (layer_eq_zero_iff_testBit _).mp h.2 i
    rw [Nat.testBit_and] at h1 h2
    rw [Nat.testBit_and, Nat.testBit_or]
    exact (hB _ _ _).mpr ⟨h1, h2⟩

/-- Der Schnitt mit der Vereinigung einer ganzen Liste von Masken ist genau
dann leer, wenn jeder einzelne Schnitt leer ist. -/
theorem layer_and_foldr_eq_zero (a : ℕ) (l : List ℕ) :
    a &&& l.foldr Nat.lor 0 = 0 ↔ ∀ x ∈ l, a &&& x = 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.foldr_cons]
    change a &&& (x ||| l.foldr Nat.lor 0) = 0 ↔ _
    rw [layer_and_lor_eq_zero, ih]
    constructor
    · intro h y hy
      rcases List.mem_cons.mp hy with he | hm
      · rw [he]
        exact h.1
      · exact h.2 y hm
    · intro h
      exact ⟨h x (List.mem_cons.mpr (Or.inl rfl)),
        fun y hy => h y (List.mem_cons.mpr (Or.inr hy))⟩

/-- Die Schichtmaske wird genau dann verfehlt, wenn jede Positionsmaske
der Schicht verfehlt wird. -/
theorem and_layerMask_eq_zero {n k : ℕ} {rs : Code} {a : ℕ} :
    a &&& layerMask n k rs = 0 ↔ ∀ j < k, a &&& positionMask rs (n+j) = 0 := by
  unfold layerMask
  rw [layer_and_foldr_eq_zero]
  constructor
  · intro h j hj
    exact h _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  · intro h x hx
    obtain ⟨j, hj, he⟩ := List.mem_map.mp hx
    rw [← he]
    exact h j (List.mem_range.mp hj)

/-- Für eine verwirklichte Erweiterung stimmen der allgemeine und der
schnelle Wachstumstest überein. -/
theorem growsLayer_eq_fastLayer {n k : ℕ} {rs : Code} {b : ℕ} (hb : Bounded rs)
    (hl : rs.length = n+k) (ht : ∀ j < k, directTerminal rs (n+j) = true)
    (hr : Realizes (liftCode rs b)) :
    growsLayer n k rs b = fastLayer n k rs b := by
  obtain ⟨G, _, zs, hq⟩ := hr
  -- Vergleich an einer einzelnen Position der Schicht
  have he : ∀ j < k, (terminal (liftCode rs b) (n+j) = true ↔
      b &&& positionMask rs (n+j) = 0) := by
    intro j hj
    have hi : n+j < rs.length := by omega
    have hi' : n+j < (liftCode rs b).length := by
      rw [liftCode_length]
      omega
    rw [hq.directTerminal_eq (liftCode_bounded hb b) (n+j) hi']
    exact directTerminal_lift hb hi (ht j hj) b
  -- Zusammenfassung aller Positionen
  have hall : ((List.range k).all fun j => terminal (liftCode rs b) (n+j)) = true ↔
      b &&& layerMask n k rs = 0 := by
    rw [List.all_eq_true, and_layerMask_eq_zero]
    constructor
    · intro h j hj
      exact (he j hj).mp (h j (List.mem_range.mpr hj))
    · intro h j hj
      have hj' := List.mem_range.mp hj
      exact (he j hj').mpr (h j hj')
  unfold growsLayer fastLayer
  cases h : ((List.range k).all fun j => terminal (liftCode rs b) (n+j)) with
  | true =>
    have hz := hall.mp h
    rw [hz]
    first
      | rfl
      | simp
  | false =>
    have hne : b &&& layerMask n k rs ≠ 0 := by
      intro hz
      have hw := hall.mpr hz
      rw [h] at hw
      exact Bool.false_ne_true hw
    exact (bne_iff_ne.mpr hne).symm

/-- Die Liste der zulässigen Masken lässt sich mit dem schnellen Test
berechnen. -/
theorem viable_fastLayer {n k : ℕ} {rs : Code} (hb : Bounded rs)
    (hl : rs.length = n+k) (ht : ∀ j < k, directTerminal rs (n+j) = true) :
    viable rs (growsLayer n k) = viable rs (fastLayer n k) := by
  unfold viable
  apply List.filter_congr
  intro b h
  exact growsLayer_eq_fastLayer hb hl ht (normal_sound hb h)

/-- Fassung für Zertifikate: Die Voraussetzung an die letzte Schicht wird
durch einen Booleschen Test geprüft. -/
theorem fastLayer_of_check {n k : ℕ} {rs : Code} {vs : List ℕ}
    (hb : Bounded rs) (hl : rs.length = n+k)
    (ht : (List.range k).all (fun j => directTerminal rs (n+j)) = true)
    (hc : viable rs (fastLayer n k) = vs) : viable rs (growsLayer n k) = vs := by
  have ht' : ∀ j < k, directTerminal rs (n+j) = true := by
    intro j hj
    exact List.all_eq_true.mp ht j (List.mem_range.mpr hj)
  rw [viable_fastLayer hb hl ht']
  exact hc

end Gruppen2048.PC
