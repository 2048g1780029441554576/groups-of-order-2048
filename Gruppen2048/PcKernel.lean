module

public import Gruppen2048.PcSymbolBase

/-!
# Parametrisierung linearer Gleichungssysteme über zwei Elementen

Bitvektoren sind natürliche Zahlen, die Addition ist das bitweise XOR.
Aus der Standardbasis `[2^0, …, 2^(n-1)]` entsteht durch schrittweise
Elimination ein Erzeugendensystem des Lösungsraums. Dabei werden keine
Bitvektoren aufgezählt; erst `combos` listet die Lösungen auf.
-/

@[expose] public section

namespace Gruppen2048.PC

/-! ## Definitionen -/

/-- Alle XOR-Kombinationen einer Liste von Erzeugern. -/
def combos : List ℕ → List ℕ
  | [] => [0]
  | a :: as => let xs := combos as; xs ++ xs.map (fun x => a ^^^ x)

/-- Ein Erzeuger `b` mit ungerader Parität wird mit dem Pivot `a` verrechnet,
ein gerader Erzeuger bleibt unverändert. -/
def kernelElim (r a b : ℕ) : ℕ :=
  if parity (r &&& b) then a ^^^ b else b

/-- Schränkt ein Erzeugendensystem auf die Lösungen einer Gleichung ein.
Der erste ungerade Erzeuger ist der Pivot und entfällt. -/
def kernelStep (r : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as =>
    if parity (r &&& a) then as.map (kernelElim r a) else a :: kernelStep r as

/-- Die Standardbasis `[2^0, …, 2^(n-1)]`. -/
def kernelBasis (n : ℕ) : List ℕ :=
  (List.range n).map (fun i => 2 ^ i)

/-- Erzeuger des Lösungsraums aller Gleichungen aus `rows` in `n` Bits. -/
def kernelGens (n : ℕ) (rows : List ℕ) : List ℕ :=
  rows.foldl (fun g r => kernelStep r g) (kernelBasis n)

/-! ## Hilfssätze zu XOR und Parität -/

theorem kernel_xor_swap (a b c : ℕ) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc a b c, ← Nat.xor_assoc b a c, Nat.xor_comm a b]

theorem kernel_xor_cancel (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc a a b, Nat.xor_self, Nat.zero_xor]

theorem kernel_xor_pair (a u v : ℕ) : (a ^^^ u) ^^^ (a ^^^ v) = u ^^^ v := by
  rw [Nat.xor_assoc a u (a ^^^ v), kernel_xor_swap u a v, kernel_xor_cancel]

/-- Die Parität ist auch im rechten Argument der Maske additiv. -/
theorem parity_and_xor (r a b : ℕ) :
    parity (r &&& (a ^^^ b)) = (parity (r &&& a) ^^ parity (r &&& b)) := by
  rw [Nat.and_comm r (a ^^^ b), Nat.and_comm r a, Nat.and_comm r b]
  exact parity_mask_xor a b r

theorem parity_and_xor_of {r u v : ℕ} {p q : Bool}
    (hu : parity (r &&& u) = p) (hv : parity (r &&& v) = q) :
    parity (r &&& (u ^^^ v)) = (p ^^ q) := by
  rw [parity_and_xor, hu, hv]

/-! ## Kombinationen -/

theorem mem_combos_cons (a : ℕ) (as : List ℕ) (x : ℕ) :
    x ∈ combos (a :: as) ↔ x ∈ combos as ∨ ∃ y ∈ combos as, a ^^^ y = x := by
  change x ∈ combos as ++ (combos as).map (fun y => a ^^^ y) ↔ _
  exact List.mem_append.trans (or_congr Iff.rfl List.mem_map)

/-- Ein am Ende angefügter Erzeuger wirkt wie einer am Anfang. -/
theorem mem_combos_append_singleton (a : ℕ) (gs : List ℕ) (x : ℕ) :
    x ∈ combos (gs ++ [a]) ↔ x ∈ combos gs ∨ ∃ y ∈ combos gs, a ^^^ y = x := by
  induction gs generalizing x with
  | nil => exact mem_combos_cons a [] x
  | cons b bs ih =>
    change x ∈ combos (b :: (bs ++ [a])) ↔ _
    simp only [mem_combos_cons, ih]
    constructor
    · rintro ((hx | ⟨z, hz, rfl⟩) | ⟨y, hy | ⟨z, hz, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inl hx)
      · exact Or.inr ⟨z, Or.inl hz, rfl⟩
      · exact Or.inl (Or.inr ⟨y, hy, rfl⟩)
      · exact Or.inr ⟨b ^^^ z, Or.inr ⟨z, hz, rfl⟩, kernel_xor_swap a b z⟩
    · rintro ((hx | ⟨z, hz, rfl⟩) | ⟨y, hy | ⟨z, hz, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inl hx)
      · exact Or.inr ⟨z, Or.inl hz, rfl⟩
      · exact Or.inl (Or.inr ⟨y, hy, rfl⟩)
      · exact Or.inr ⟨a ^^^ z, Or.inr ⟨z, hz, rfl⟩, kernel_xor_swap b a z⟩

/-- Additive Abbildungen vertauschen mit der Bildung aller Kombinationen. -/
theorem combos_map (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hx : ∀ u v, f (u ^^^ v) = f u ^^^ f v) (gs : List ℕ) :
    combos (gs.map f) = (combos gs).map f := by
  induction gs with
  | nil =>
    change ([0] : List ℕ) = [f 0]
    rw [h0]
  | cons b bs ih =>
    change combos (bs.map f) ++ (combos (bs.map f)).map (fun y => f b ^^^ y) =
      (combos bs ++ (combos bs).map (fun y => b ^^^ y)).map f
    rw [ih, List.map_append, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro y _
    exact (hx b y).symm

/-! ## Der Eliminationsschritt -/

theorem kernelElim_of_true (a : ℕ) {r b : ℕ} (h : parity (r &&& b) = true) :
    kernelElim r a b = a ^^^ b := by
  unfold kernelElim
  exact ite_eq_left h

theorem kernelElim_of_false (a : ℕ) {r b : ℕ} (h : parity (r &&& b) = false) :
    kernelElim r a b = b := by
  unfold kernelElim
  exact ite_eq_right (by simp [h])

theorem kernelElim_zero (r a : ℕ) : kernelElim r a 0 = 0 := by
  simp [kernelElim]

/-- Die Elimination ist additiv. -/
theorem kernelElim_xor (r a u v : ℕ) :
    kernelElim r a (u ^^^ v) = kernelElim r a u ^^^ kernelElim r a v := by
  cases hu : parity (r &&& u) with
  | false =>
    cases hv : parity (r &&& v) with
    | false =>
      have hp : parity (r &&& (u ^^^ v)) = false :=
        parity_and_xor_of (p := false) (q := false) hu hv
      rw [kernelElim_of_false a hp, kernelElim_of_false a hu, kernelElim_of_false a hv]
    | true =>
      have hp : parity (r &&& (u ^^^ v)) = true :=
        parity_and_xor_of (p := false) (q := true) hu hv
      rw [kernelElim_of_true a hp, kernelElim_of_false a hu, kernelElim_of_true a hv]
      exact kernel_xor_swap a u v
  | true =>
    cases hv : parity (r &&& v) with
    | false =>
      have hp : parity (r &&& (u ^^^ v)) = true :=
        parity_and_xor_of (p := true) (q := false) hu hv
      rw [kernelElim_of_true a hp, kernelElim_of_true a hu, kernelElim_of_false a hv]
      exact (Nat.xor_assoc a u v).symm
    | true =>
      have hp : parity (r &&& (u ^^^ v)) = false :=
        parity_and_xor_of (p := true) (q := true) hu hv
      rw [kernelElim_of_false a hp, kernelElim_of_true a hu, kernelElim_of_true a hv]
      exact (kernel_xor_pair a u v).symm

theorem kernelStep_of_true {r a : ℕ} (as : List ℕ) (h : parity (r &&& a) = true) :
    kernelStep r (a :: as) = as.map (kernelElim r a) := by
  simp [kernelStep, h]

theorem kernelStep_of_false {r a : ℕ} (as : List ℕ) (h : parity (r &&& a) = false) :
    kernelStep r (a :: as) = a :: kernelStep r as := by
  simp [kernelStep, h]

/-- Ein Schritt liefert genau die alten Kombinationen mit gerader Parität. -/
theorem mem_combos_kernelStep (r : ℕ) (gs : List ℕ) (x : ℕ) :
    x ∈ combos (kernelStep r gs) ↔ x ∈ combos gs ∧ parity (r &&& x) = false := by
  induction gs generalizing x with
  | nil =>
    change x ∈ ([0] : List ℕ) ↔ x ∈ ([0] : List ℕ) ∧ _
    constructor
    · intro hx
      have h0 : x = 0 := List.mem_singleton.mp hx
      refine ⟨hx, ?_⟩
      rw [h0, Nat.and_zero, parity_zero]
    · exact And.left
  | cons a as ih =>
    cases ha : parity (r &&& a) with
    | true =>
      -- Pivotfall: die Kombinationen sind das Bild unter der Elimination.
      rw [kernelStep_of_true as ha,
        combos_map (kernelElim r a) (kernelElim_zero r a) (kernelElim_xor r a),
        mem_combos_cons, List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        cases hq : parity (r &&& y) with
        | true =>
          rw [kernelElim_of_true a hq]
          exact ⟨Or.inr ⟨y, hy, rfl⟩,
            parity_and_xor_of (p := true) (q := true) ha hq⟩
        | false =>
          rw [kernelElim_of_false a hq]
          exact ⟨Or.inl hy, hq⟩
      · rintro ⟨hx | ⟨y, hy, rfl⟩, hp⟩
        · exact ⟨x, hx, kernelElim_of_false a hp⟩
        · cases hq : parity (r &&& y) with
          | true => exact ⟨y, hy, kernelElim_of_true a hq⟩
          | false =>
            have h := parity_and_xor_of ha hq
            exact absurd (hp.symm.trans h) (by decide)
    | false =>
      -- Gerader Erzeuger: er bleibt erhalten, der Rest folgt per Induktion.
      rw [kernelStep_of_false as ha, mem_combos_cons, mem_combos_cons]
      constructor
      · rintro (hx | ⟨y, hy, rfl⟩)
        · have h := (ih x).mp hx
          exact ⟨Or.inl h.1, h.2⟩
        · have h := (ih y).mp hy
          exact ⟨Or.inr ⟨y, h.1, rfl⟩,
            parity_and_xor_of (p := false) (q := false) ha h.2⟩
      · rintro ⟨hx | ⟨y, hy, rfl⟩, hp⟩
        · exact Or.inl ((ih x).mpr ⟨hx, hp⟩)
        · cases hq : parity (r &&& y) with
          | true =>
            have h := parity_and_xor_of ha hq
            exact absurd (hp.symm.trans h) (by decide)
          | false => exact Or.inr ⟨y, (ih y).mpr ⟨hy, hq⟩, rfl⟩

/-! ## Die Standardbasis -/

/-- Das Löschen des obersten Bits verkleinert den Bitvektor. -/
theorem two_pow_xor_lt {n bits : ℕ} (hlo : 2 ^ n ≤ bits) (hhi : bits < 2 ^ (n + 1)) :
    2 ^ n ^^^ bits < 2 ^ n := by
  have hpos : (0 : ℕ) < 2 ^ n := Nat.two_pow_pos n
  rw [Nat.pow_succ] at hhi
  have hone : bits / 2 ^ n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hshift : (2 ^ n ^^^ bits) >>> n = (2 ^ n >>> n) ^^^ (bits >>> n) :=
    Nat.eq_of_testBit_eq fun i => by
      simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
  have hzero : (2 ^ n ^^^ bits) / 2 ^ n = 0 := by
    rw [← Nat.shiftRight_eq_div_pow, hshift, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_self hpos, hone, Nat.xor_self]
  rcases Nat.lt_or_ge (2 ^ n ^^^ bits) (2 ^ n) with h | h
  · exact h
  · have hdiv := Nat.div_pos h hpos
    rw [hzero] at hdiv
    exact absurd hdiv (Nat.lt_irrefl 0)

/-- Die Kombinationen der Standardbasis sind genau die Zahlen unter `2 ^ n`. -/
theorem mem_combos_kernelBasis (n bits : ℕ) :
    bits ∈ combos (kernelBasis n) ↔ bits < 2 ^ n := by
  induction n generalizing bits with
  | zero =>
    have h : kernelBasis 0 = [] := by simp [kernelBasis]
    rw [h, Nat.pow_zero]
    constructor
    · intro hb
      have h0 : bits = 0 := List.mem_singleton.mp hb
      omega
    · intro hb
      have h0 : bits = 0 := by omega
      exact List.mem_singleton.mpr h0
  | succ n ih =>
    have h : kernelBasis (n + 1) = kernelBasis n ++ [2 ^ n] := by
      simp [kernelBasis, List.range_succ]
    have hs : (2 : ℕ) ^ n < 2 ^ (n + 1) := by
      have hpos : (0 : ℕ) < 2 ^ n := Nat.two_pow_pos n
      rw [Nat.pow_succ]
      omega
    rw [h, mem_combos_append_singleton, ih bits]
    constructor
    · rintro (hb | ⟨y, hy, rfl⟩)
      · exact Nat.lt_trans hb hs
      · exact Nat.xor_lt_two_pow hs (Nat.lt_trans ((ih y).mp hy) hs)
    · intro hb
      rcases Nat.lt_or_ge bits (2 ^ n) with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr ⟨2 ^ n ^^^ bits, (ih _).mpr (two_pow_xor_lt hge hb),
          kernel_xor_cancel (2 ^ n) bits⟩

/-! ## Das gesamte Gleichungssystem -/

/-- Schrittweises Einschränken eines beliebigen Erzeugendensystems. -/
theorem mem_combos_foldl_kernelStep (rows gs : List ℕ) (bits : ℕ) :
    bits ∈ combos (rows.foldl (fun g r => kernelStep r g) gs) ↔
      bits ∈ combos gs ∧ ∀ r ∈ rows, parity (r &&& bits) = false := by
  induction rows generalizing gs with
  | nil => exact ⟨fun h => ⟨h, fun r hr => by cases hr⟩, And.left⟩
  | cons r rows ih =>
    change bits ∈ combos
      (rows.foldl (fun g r => kernelStep r g) (kernelStep r gs)) ↔ _
    rw [ih, mem_combos_kernelStep]
    constructor
    · rintro ⟨⟨hb, hr⟩, hrows⟩
      refine ⟨hb, fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact hr
      · exact hrows s hs'
    · rintro ⟨hb, h⟩
      exact ⟨⟨hb, h r (List.mem_cons.mpr (Or.inl rfl))⟩,
        fun s hs => h s (List.mem_cons.mpr (Or.inr hs))⟩

/-- Hauptsatz: die Kombinationen von `kernelGens n rows` sind genau die
Bitvektoren der Länge `n`, die alle Gleichungen erfüllen. -/
theorem kernelGens_iff (n : ℕ) (rows : List ℕ) (bits : ℕ) :
    bits ∈ combos (kernelGens n rows) ↔
      bits < 2 ^ n ∧ ∀ r ∈ rows, parity (r &&& bits) = false := by
  unfold kernelGens
  exact (mem_combos_foldl_kernelStep rows (kernelBasis n) bits).trans
    (and_congr (mem_combos_kernelBasis n bits) Iff.rfl)

end Gruppen2048.PC
