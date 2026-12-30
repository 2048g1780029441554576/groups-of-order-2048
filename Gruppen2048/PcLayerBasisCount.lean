module

public import Gruppen2048.PcLayerModel

/-!
# Anzahl und Abschluss der Masken eines Unterraums

Die Kombinationen einer Liste beginnen mit der leeren Summe. Gibt keine
nichtleere Auswahl die Null, so sind die beiden Hälften der rekursiven
Aufzählung disjunkt. Denn jeder gemeinsame Wert würde den ersten Vektor
als Summe der übrigen darstellen. Die k Basisvektoren liefern daher
genau 2ᵏ − 1 verschiedene nichtleere Summen.
-/

@[expose] public section

namespace Gruppen2048.PC

theorem combos_eq_zero_cons_tail (l : List ℕ) : combos l = 0 :: (combos l).tail := by
  obtain ⟨ys,he⟩ := exists_combos_eq_zero_cons l
  rw [he]
  rfl

theorem combos_length (l : List ℕ) : (combos l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [combos_cons_eq_append, List.length_append, List.length_map, ih,
      List.length_cons, pow_succ, Nat.mul_two]

/-- Die Menge aller Kombinationen ist unter XOR abgeschlossen,
auch bei linear abhängigen Erzeugern. -/
theorem combos_xor {l : List ℕ} {x y : ℕ} (hx : x ∈ combos l) (hy : y ∈ combos l) :
    x ^^^ y ∈ combos l := by
  induction l generalizing x y with
  | nil =>
    simp only [combos,List.mem_singleton] at hx hy ⊢
    rw [hx,hy,Nat.xor_self]
  | cons a l ih =>
    rw [mem_combos_cons] at hx hy ⊢
    rcases hx with hx | ⟨u,hu,rfl⟩ <;> rcases hy with hy | ⟨v,hv,rfl⟩
    · exact Or.inl (ih hx hy)
    · exact Or.inr ⟨_,ih hx hv,kernel_xor_swap a x v⟩
    · exact Or.inr ⟨_,ih hu hy,(Nat.xor_assoc a u y).symm⟩
    · rw [kernel_xor_pair]
      exact Or.inl (ih hu hv)

/-- Genau dann, wenn die Null nur als leere Summe vorkommt, gibt es
in der gesamten Kombinationenliste keine Wiederholung. -/
theorem combos_nodup_iff (l : List ℕ) : (combos l).Nodup ↔ 0 ∉ (combos l).tail := by
  constructor
  · intro hn
    rw [combos_eq_zero_cons_tail, List.nodup_cons] at hn
    exact hn.1
  · intro hz
    induction l with
    | nil => simp [combos]
    | cons a l ih =>
      rw [tail_combos_cons_eq_append] at hz
      have hn := ih (fun h => hz (List.mem_append_left _ h))
      rw [combos_cons_eq_append, List.nodup_append]
      have hi : Function.Injective (fun y => a ^^^ y) := by
        intro u v h
        exact (kernel_xor_cancel a u).symm.trans
          ((congrArg (fun w => a ^^^ w) h).trans (kernel_xor_cancel a v))
      refine ⟨hn,hn.map hi,?_⟩
      intro x hx y hy he
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      apply hz
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨v ^^^ x,combos_xor hv hx,by
        rw [← Nat.xor_assoc, ← he, Nat.xor_self]⟩

/-- Zwei verschiedene Summen ergeben stets eine nichtleere Summe. -/
theorem tail_combos_xor {l : List ℕ} {x y : ℕ}
    (hx : x ∈ (combos l).tail) (hy : y ∈ (combos l).tail) (hne : x ≠ y) :
    x ^^^ y ∈ (combos l).tail := by
  have hm := combos_xor (List.mem_of_mem_tail hx) (List.mem_of_mem_tail hy)
  rw [combos_eq_zero_cons_tail, List.mem_cons] at hm
  refine hm.resolve_left fun h => hne ?_
  have hxy := kernel_xor_cancel x y
  rwa [h,Nat.xor_zero] at hxy

variable {k : ℕ}

theorem maskLines_length (b : Fin k → ℕ) : (maskLines b).length + 1 = 2 ^ k := by
  have h := combos_length ((List.finRange k).map b)
  rw [combos_eq_zero_cons_tail, List.length_cons, List.length_map, List.length_finRange] at h
  exact h

theorem maskLines_nodup {b : Fin k → ℕ} (hz : 0 ∉ maskLines b) : (maskLines b).Nodup :=
  ((combos_nodup_iff ((List.finRange k).map b)).mpr hz).tail

theorem maskLines_xor {b : Fin k → ℕ} {x y : ℕ}
    (hx : x ∈ maskLines b) (hy : y ∈ maskLines b) (hne : x ≠ y) :
    x ^^^ y ∈ maskLines b :=
  tail_combos_xor hx hy hne

theorem maskLines_basis_mem (b : Fin k → ℕ) (i : Fin k) : b i ∈ maskLines b := by
  exact (mem_tail_combos_map b (List.finRange k) (b i)).mpr
    ⟨[i],List.singleton_sublist.mpr (List.mem_finRange i),List.cons_ne_nil _ _,
      by rw [maskSum,maskSum,Nat.xor_zero]⟩

end Gruppen2048.PC
