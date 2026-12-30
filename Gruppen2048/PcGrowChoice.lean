module

public import Gruppen2048.PcGrowFlag

/-!
# Existenz einer normierten Fahnenergänzung

Spannt `bs` einen echten Teil des Raums der Familie `d` auf, so gibt es eine
Linie außerhalb dieses Teils. Die kleinste solche Linie `x` ist zugleich das
kleinste Element ihrer Nebenklasse und wird daher von `growFlag` aufgezählt.
Alle nichtleeren Summen von `x :: bs` liegen wieder im Raum von `d`.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Zweimaliges Addieren von rechts hebt sich auf. -/
private theorem grow_xor_cancel_right (x a : ℕ) : (x ^^^ a) ^^^ a = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Bleibt `x` beim Addieren von `a` unverändert, so ist `a` die Null. -/
private theorem grow_eq_zero_of_eq_xor {x a : ℕ} (he : x = x ^^^ a) : a = 0 := by
  have h1 : x ^^^ (x ^^^ a) = a := by
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  rw [← he, Nat.xor_self] at h1
  exact h1.symm

/-- Die Anzahl der nichtleeren Summen einer Liste. -/
private theorem grow_tail_length (bs : List ℕ) :
    (combos bs).tail.length + 1 = 2 ^ bs.length := by
  have h := combos_length bs
  rw [combos_eq_zero_cons_tail, List.length_cons] at h
  exact h

/-- Aus Anzahlgründen gibt es eine Linie außerhalb der Summen von `bs`. -/
private theorem grow_exists_outside {k : ℕ} {d : Fin k → ℕ} {bs : List ℕ}
    (hz : 0 ∉ maskLines d) (hlt : bs.length < k) :
    ∃ x, x ∈ maskLines d ∧ x ∉ (combos bs).tail := by
  refine Classical.byContradiction fun hno => ?_
  have hsub : maskLines d ⊆ (combos bs).tail := by
    intro y hy
    by_cases hyT : y ∈ (combos bs).tail
    · exact hyT
    · exact (hno ⟨y,hy,hyT⟩).elim
  have hle : (maskLines d).length ≤ (combos bs).tail.length :=
    List.Nodup.length_le_of_subset (maskLines_nodup hz) hsub
  have hl : (maskLines d).length + 1 = 2 ^ k := maskLines_length d
  have ht : (combos bs).tail.length + 1 = 2 ^ bs.length := grow_tail_length bs
  have hp : 2 ^ bs.length < 2 ^ k := Nat.pow_lt_pow_right (by decide) hlt
  omega

/-- Unter den Linien außerhalb der Summen von `bs` gibt es eine kleinste. -/
private theorem grow_exists_min {k : ℕ} {d : Fin k → ℕ} {bs : List ℕ}
    (hz : 0 ∉ maskLines d) (hlt : bs.length < k) :
    ∃ x, x ∈ maskLines d ∧ x ∉ (combos bs).tail ∧
      ∀ y, y ∈ maskLines d → y ∉ (combos bs).tail → x ≤ y := by
  have hex := grow_exists_outside hz hlt
  exact ⟨Nat.find hex,(Nat.find_spec hex).1,(Nat.find_spec hex).2,
    fun y hy hn => Nat.find_min' hex ⟨hy,hn⟩⟩

/-- Eine von Null verschiedene Zahl außerhalb der nichtleeren Summen bleibt
beim Addieren einer solchen Summe außerhalb. -/
private theorem grow_xor_outside {bs : List ℕ} {x a : ℕ} (hx0 : x ≠ 0)
    (hx : x ∉ (combos bs).tail) (ha : a ∈ (combos bs).tail) :
    x ^^^ a ∉ (combos bs).tail := by
  intro h
  have hm : (x ^^^ a) ^^^ a ∈ combos bs :=
    combos_xor (List.mem_of_mem_tail h) (List.mem_of_mem_tail ha)
  rw [grow_xor_cancel_right, combos_eq_zero_cons_tail, List.mem_cons] at hm
  rcases hm with hm | hm
  · exact hx0 hm
  · exact hx hm

/-- Beschreibung der Einträge von `growFlag` in der benötigten Richtung. -/
private theorem grow_mem_growFlag {vs bs : List ℕ} {x : ℕ} (hx : x ∈ vs)
    (ha : ∀ a ∈ (combos bs).tail, x < x ^^^ a ∧ x ^^^ a ∈ vs) :
    x :: bs ∈ growFlag vs bs := by
  unfold growFlag
  refine List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,?_⟩,rfl⟩
  refine List.all_eq_true.mpr ?_
  intro a hm
  have h1 : decide (x < (x ^^^ a)) = true := decide_eq_true (ha a hm).1
  have h2 : vs.contains (x ^^^ a) = true := by
    simpa using (ha a hm).2
  show (decide (x < (x ^^^ a)) && vs.contains (x ^^^ a)) = true
  rw [Bool.and_eq_true]
  exact ⟨h1,h2⟩

/-- Jede Fahne im Raum der Familie `d`, die noch nicht die volle Länge hat,
lässt sich durch einen Eintrag von `growFlag` innerhalb des Raums ergänzen. -/
theorem chooseGrowFlag {k : ℕ} {d : Fin k → ℕ} {vs bs : List ℕ}
    (hz : 0 ∉ maskLines d) (hs : ∀ x ∈ maskLines d, x ∈ vs)
    (hb : ∀ a ∈ (combos bs).tail, a ∈ maskLines d) (hlt : bs.length < k) :
    ∃ cs ∈ growFlag vs bs, ∀ b ∈ (combos cs).tail, b ∈ maskLines d := by
  -- Die kleinste Linie außerhalb der bisherigen Fahne.
  obtain ⟨x,hxS,hxT,hmin⟩ := grow_exists_min (bs := bs) hz hlt
  have hx0 : x ≠ 0 := by
    intro h
    rw [h] at hxS
    exact hz hxS
  -- Die ganze Nebenklasse von `x` liegt im Raum von `d`.
  have hcoset : ∀ a ∈ (combos bs).tail, x ^^^ a ∈ maskLines d := by
    intro a ha
    have hne : x ≠ a := by
      intro h
      rw [h] at hxT
      exact hxT ha
    exact maskLines_xor hxS (hb a ha) hne
  -- Innerhalb der Nebenklasse ist `x` das kleinste Element.
  have hless : ∀ a ∈ (combos bs).tail, x < x ^^^ a := by
    intro a ha
    have hle : x ≤ x ^^^ a :=
      hmin (x ^^^ a) (hcoset a ha) (grow_xor_outside hx0 hxT ha)
    have hne : x ≠ x ^^^ a := by
      intro he
      have h0 : a = 0 := grow_eq_zero_of_eq_xor he
      have haS : a ∈ maskLines d := hb a ha
      rw [h0] at haS
      exact hz haS
    exact Nat.lt_of_le_of_ne hle hne
  refine ⟨x :: bs,grow_mem_growFlag (hs x hxS)
    (fun a ha => ⟨hless a ha,hs _ (hcoset a ha)⟩),?_⟩
  -- Jede nichtleere Summe von `x :: bs` liegt im Raum von `d`.
  intro y hy
  rw [tail_combos_cons_eq_append, List.mem_append, List.mem_map] at hy
  rcases hy with hy | ⟨u,hu,he⟩
  · -- Die Summe verwendet `x` nicht.
    exact hb y hy
  · -- Die Summe verwendet `x`.
    have he' : x ^^^ u = y := he
    rw [← he']
    rw [combos_eq_zero_cons_tail, List.mem_cons] at hu
    rcases hu with hu | hu
    · rw [hu, Nat.xor_zero]
      exact hxS
    · exact hcoset u hu

end Gruppen2048.PC
