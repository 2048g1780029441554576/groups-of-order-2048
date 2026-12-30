module

public import Gruppen2048.CubicBlockBits

/-! Die Schlupfwörter `ws ++ slots m k us` beschreiben genau die
abgeflachten Blockdaten, die entweder nur aus einer Auswertung in Block
null oder aus einer einzelnen Speiche bestehen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {k m : ℕ}

/-! ### Hilfssätze über blockweise Koordinaten -/

/-- Ein Bitvektor ist durch seine blockweisen Koordinaten bestimmt. -/
theorem slackWord_ext {n : ℕ} {x y : Vec (n*m)}
    (h : ∀ (j : Fin n) (z : Fin m),
      x (finProdFinEquiv (j,z)) = y (finProdFinEquiv (j,z))) : x = y := by
  funext a
  obtain ⟨⟨j,z⟩, rfl⟩ := finProdFinEquiv.surjective a
  exact h j z

/-- Koordinaten eines Vektors, der nur unter einer Bedingung auftritt. -/
theorem slackWord_if (C : V ≃ₗ[F] Vec m) (p : Prop) [Decidable p] (v : V)
    (z : Fin m) :
    C (if p then v else 0) z = if p then C v z else 0 := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    exact congrFun (map_zero C) z

/-! ### Zeilen der beiden Arten von Blockdaten -/

/-- Eine reine Auswertung besetzt nur Block null. -/
theorem slackWord_row_pin (v : V) (j : Fin (k+1)) :
    rowAt (pin k v) j = if (0 : Fin (k+1)) = j then v else 0 := by
  cases j using Fin.cases with
  | zero =>
    have h : rowAt (pin k v) 0 = v := rfl
    exact h.trans (ite_eq_left (rfl : (0 : Fin (k+1)) = 0)).symm
  | succ a =>
    have h : rowAt (pin k v) a.succ = 0 := by
      change (0 : Vec k →ₗ[F] V) (unit a) = 0
      exact LinearMap.zero_apply _
    have hs : ¬ (0 : Fin (k+1)) = a.succ := fun e => Fin.succ_ne_zero a e.symm
    exact h.trans (ite_eq_right hs).symm

/-- Eine einzelne Speiche `i` besetzt nur Block `i.succ`. -/
theorem slackWord_row_slot (i : Fin k) (v : V) (j : Fin (k+1)) :
    rowAt (injectSlot i v) j = if i.succ = j then v else 0 := by
  cases j using Fin.cases with
  | zero =>
    have h : rowAt (injectSlot i v) 0 = 0 := rfl
    have hs : ¬ i.succ = (0 : Fin (k+1)) := Fin.succ_ne_zero i
    exact h.trans (ite_eq_right hs).symm
  | succ a =>
    change (unit a : Vec k) i • v = _
    by_cases h : i = a
    · have hu : (unit a : Vec k) i = 1 := by
        change (if a = i then (1 : F) else 0) = 1
        exact ite_eq_left h.symm
      rw [hu, one_smul, ite_eq_left (congrArg Fin.succ h)]
    · have hu : (unit a : Vec k) i = 0 := by
        change (if a = i then (1 : F) else 0) = 0
        exact ite_eq_right (fun e : a = i => h e.symm)
      have hs : ¬ i.succ = a.succ := fun e => h (Fin.succ_inj.mp e)
      rw [hu, zero_smul, ite_eq_right hs]

/-! ### Abflachung von Blockdaten mit einem einzigen besetzten Block -/

/-- Ist nur Block `i` besetzt, so ist die Abflachung das um `i` Blöcke
verschobene Wort. -/
theorem slackWord_single (C : V ≃ₗ[F] Vec m) {D : Blocks k V} {v : V} {x : ℕ}
    (i : Fin (k+1)) (hx : x < 2 ^ m) (h : C v = unpack m x)
    (hD : ∀ j : Fin (k+1), rowAt D j = if i = j then v else 0) :
    flatten C k D = unpack ((k+1)*m) (x <<< (i.val*m)) := by
  apply slackWord_ext (n := k+1) (m := m)
  intro j z
  rw [flatten_apply, hD j, slackWord_if C (i = j) v z, h]
  exact (shift_block (k := k+1) hx i j z).symm

/-- Die Abflachung einer reinen Auswertung ist das unverschobene Wort. -/
theorem slackWord_pin (C : V ≃ₗ[F] Vec m) {v : V} {x : ℕ}
    (hx : x < 2 ^ m) (h : C v = unpack m x) :
    flatten C k (pin k v) = unpack ((k+1)*m) x := by
  have hs : x <<< ((0 : Fin (k+1)).val * m) = x := by simp
  have h0 := slackWord_single (k := k) C 0 hx h (slackWord_row_pin v)
  rw [hs] at h0
  exact h0

/-- Die Abflachung einer Speiche ist das um `i+1` Blöcke verschobene Wort. -/
theorem slackWord_slot (C : V ≃ₗ[F] Vec m) (i : Fin k) {v : V} {x : ℕ}
    (hx : x < 2 ^ m) (h : C v = unpack m x) :
    flatten C k (injectSlot i v) =
      unpack ((k+1)*m) (x <<< ((i.val+1)*m)) := by
  have h0 := slackWord_single (k := k) C i.succ hx h (slackWord_row_slot i v)
  rw [Fin.val_succ] at h0
  exact h0

/-! ### Die Liste der verschobenen Wörter -/

/-- Zugehörigkeit zur Liste der verschobenen Wörter. -/
theorem slackWord_mem_slots {us : List ℕ} {y : ℕ} :
    y ∈ slots m k us ↔
      ∃ i : Fin k, ∃ a ∈ us, a <<< ((i.val+1)*m) = y := by
  unfold slots
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, hy⟩
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hy
    exact ⟨⟨i, List.mem_range.mp hi⟩, a, ha, he⟩
  · rintro ⟨i, a, ha, he⟩
    exact ⟨i.val, List.mem_range.mpr i.isLt, List.mem_map.mpr ⟨a, ha, he⟩⟩

/-! ### Hauptsatz -/

/-- Die Werte der Schlupfwörter sind genau die Abflachungen der
Auswertungen aus `ws` und der Speichen mit Werten aus `us`. -/
theorem slack_words (C : V ≃ₗ[F] Vec m) (k : ℕ) {us ws : List ℕ}
    (hu : ∀ a ∈ us, a < 2^m) (hw : ∀ a ∈ ws, a < 2^m) :
    values ((k+1)*m) (ws ++ slots m k us) =
      (flatten C k) '' ((pin k '' vectors C ws) ∪
        {D : Blocks k V | ∃ (i : Fin k) (v : V),
          v ∈ vectors C us ∧ injectSlot i v = D}) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases List.mem_append.mp hx with h | h
    · -- Wörter aus `ws` stammen von Auswertungen.
      have hv : C (C.symm (unpack m x)) = unpack m x :=
        LinearEquiv.apply_symm_apply C _
      exact ⟨pin k (C.symm (unpack m x)),
        Or.inl ⟨C.symm (unpack m x), ⟨x, h, hv⟩, rfl⟩,
        slackWord_pin C (hw x h) hv⟩
    · -- Verschobene Wörter stammen von Speichen.
      obtain ⟨i, a, ha, rfl⟩ := slackWord_mem_slots.mp h
      have hv : C (C.symm (unpack m a)) = unpack m a :=
        LinearEquiv.apply_symm_apply C _
      exact ⟨injectSlot i (C.symm (unpack m a)),
        Or.inr ⟨i, C.symm (unpack m a), ⟨a, ha, hv⟩, rfl⟩,
        slackWord_slot C i (hu a ha) hv⟩
  · rintro ⟨D, hD, rfl⟩
    rcases hD with ⟨v, ⟨x, hx, hv⟩, rfl⟩ | ⟨i, v, ⟨a, ha, hv⟩, rfl⟩
    · exact ⟨x, List.mem_append.mpr (Or.inl hx),
        (slackWord_pin C (hw x hx) hv).symm⟩
    · exact ⟨a <<< ((i.val+1)*m),
        List.mem_append.mpr (Or.inr (slackWord_mem_slots.mpr ⟨i, a, ha, rfl⟩)),
        (slackWord_slot C i (hu a ha) hv).symm⟩

end Gruppen2048.Binary.Third.Pairing
