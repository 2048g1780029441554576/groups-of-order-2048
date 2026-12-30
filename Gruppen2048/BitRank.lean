module

public import Gruppen2048.Forms
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Nat.Bitwise

/-!
# Rang von binären Spalten in Bitdarstellung

Ein Pivot x eliminiert sein höchstes gesetztes Bit aus jeder weiteren
Spalte y. Dazu genügt der kleinere Wert von y und x XOR y. Die Auswertung
braucht weder den Bitindex noch einen Vektor über dem Zweierkörper.
Der Beweis identifiziert die erhaltene Zahl mit der Dimension des Spanns.
-/

@[expose] public section

namespace Gruppen2048.Binary

/-- Bit i ist die Koordinate i im binären Vektorraum. -/
def unpack (n x : ℕ) : Vec n := fun i => if x.testBit i.val then 1 else 0

@[simp] theorem unpack_zero (n : ℕ) : unpack n 0 = 0 := by
  funext i
  simp [unpack]

theorem unpack_xor (n x y : ℕ) : unpack n (x ^^^ y) = unpack n x + unpack n y := by
  funext i
  rw [Pi.add_apply, unpack, unpack, unpack, Nat.testBit_xor]
  cases x.testBit i.val <;> cases y.testBit i.val <;> decide

namespace BitRank

/-- Elimination mit nur einem XOR und einem Vergleich. -/
def clear (x y : ℕ) : ℕ :=
  Bool.casesOn (Nat.ble y (Nat.xor x y)) (Nat.xor x y) y

/-- Direkte Listenrekursion spart Reduktionsschritte im Lean-Kernel. -/
noncomputable def sweep (x : ℕ) : List ℕ → List ℕ :=
  List.rec [] (fun y _ ih => clear x y :: ih)

def sweepExec (x : ℕ) := List.map (clear x)

/-- Für ausführbaren Code ist die gewöhnliche Listenabbildung äquivalent. -/
@[csimp] theorem sweep_exec : @sweep = @sweepExec := by
  funext x ys
  induction ys with
  | nil => rfl
  | cons y ys ih => exact congrArg (List.cons (clear x y)) ih

def go : ℕ → List ℕ → ℕ :=
  Nat.rec (fun _ => 0) (fun _ ih => fun xs =>
    List.casesOn xs 0 (fun x ys =>
      Bool.casesOn (Nat.beq x 0) (Nat.succ (ih (sweep x ys))) (ih ys)))

private theorem clear_eq (x y : ℕ) : clear x y = if y ≤ x ^^^ y then y else x ^^^ y := by
  unfold clear
  cases h : Nat.ble y (Nat.xor x y) with
  | false =>
    have hn : ¬ y ≤ x ^^^ y := fun hle => Bool.false_ne_true (h.symm.trans (Nat.ble_eq.mpr hle))
    rw [ite_eq_right hn]
    rfl
  | true =>
    rw [ite_eq_left (show y ≤ x ^^^ y from Nat.ble_eq.mp h)]

private theorem clear_high {x : ℕ} (hx : x ≠ 0) (y : ℕ) :
    (clear x y).testBit x.log2 = false := by
  have above (j) (hj : x.log2 < j) : (x ^^^ y).testBit j = y.testBit j := by
    rw [Nat.testBit_xor, Nat.testBit_lt_two_pow ((Nat.log2_lt hx).mp hj), Bool.false_xor]
  rw [clear_eq]
  cases hy : y.testBit x.log2 with
  | false =>
    have hbit : (x ^^^ y).testBit x.log2 = true := by
      rw [Nat.testBit_xor, Nat.testBit_log2 hx, hy]; rfl
    rw [ite_eq_left (Nat.lt_of_testBit _ hy hbit (fun j hj => (above j hj).symm)).le, hy]
  | true =>
    have hbit : (x ^^^ y).testBit x.log2 = false := by
      rw [Nat.testBit_xor, Nat.testBit_log2 hx, hy]; rfl
    rw [ite_eq_right (Nat.lt_of_testBit _ hbit hy above).not_ge, hbit]

private theorem clear_bound {x y n : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    clear x y < 2 ^ n := by
  rw [clear_eq]
  split
  · exact hy
  · exact Nat.xor_lt_two_pow hx hy

private def colsSpan (n : ℕ) (xs : List ℕ) :=
  Submodule.span F {v | v ∈ xs.map (unpack n)}

variable {n x : ℕ} {ys : List ℕ} {W : Submodule F (Vec n)}

private theorem colsSpan_le : colsSpan n ys ≤ W ↔ ∀ y ∈ ys, unpack n y ∈ W := by
  rw [colsSpan, Submodule.span_le]
  constructor
  · intro h y hy
    exact h (List.mem_map_of_mem hy)
  · intro h v hv
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    exact h y hy

private theorem colsSpan_cons (n x : ℕ) (ys : List ℕ) :
    colsSpan n (x :: ys) = colsSpan n ys ⊔ Submodule.span F {unpack n x} := by
  have he : {v | v ∈ (x :: ys).map (unpack n)} =
      insert (unpack n x) {v | v ∈ ys.map (unpack n)} := by ext v; simp
  rw [colsSpan, he, Submodule.span_insert, sup_comm]
  rfl

private theorem clear_mem (hx : unpack n x ∈ W) (y : ℕ) :
    unpack n (clear x y) ∈ W ↔ unpack n y ∈ W := by
  rw [clear_eq]
  split
  · exact Iff.rfl
  · rw [unpack_xor]
    constructor
    · intro h
      simpa using W.sub_mem h hx
    · exact W.add_mem hx

private theorem span_sweep (n x : ℕ) (ys : List ℕ) :
    colsSpan n (x :: ys) = colsSpan n (sweep x ys) ⊔ Submodule.span F {unpack n x} := by
  rw [colsSpan_cons, sweep_exec, sweepExec]
  have aux (W : Submodule F (Vec n)) (hx : unpack n x ∈ W) :
      colsSpan n (ys.map (clear x)) ≤ W ↔ colsSpan n ys ≤ W := by
    rw [colsSpan_le, colsSpan_le]
    constructor
    · intro h y hy
      exact (clear_mem hx y).mp (h _ (List.mem_map_of_mem hy))
    · intro h z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact (clear_mem hx y).mpr (h y hy)
  have incl (W : Submodule F (Vec n)) :
      (colsSpan n ys ⊔ Submodule.span F {unpack n x} ≤ W) ↔
      (colsSpan n (ys.map (clear x)) ⊔ Submodule.span F {unpack n x} ≤ W) := by
    rw [sup_le_iff, sup_le_iff, Submodule.span_singleton_le_iff_mem]
    exact ⟨fun h => ⟨(aux W h.2).mpr h.1, h.2⟩, fun h => ⟨(aux W h.2).mp h.1, h.2⟩⟩
  exact le_antisymm ((incl _).mpr le_rfl) ((incl _).mp le_rfl)

private theorem pivot_not_mem (hx : x ≠ 0) (hxn : x < 2 ^ n) (ys : List ℕ) :
    unpack n x ∉ colsSpan n (sweep x ys) := by
  let i : Fin n := ⟨x.log2, (Nat.log2_lt hx).mpr hxn⟩
  let p : Vec n →ₗ[F] F := LinearMap.proj i
  have hz : colsSpan n (sweep x ys) ≤ LinearMap.ker p := by
    rw [sweep_exec, sweepExec, colsSpan_le]
    intro z hz
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
    change (if (clear x y).testBit x.log2 then (1 : F) else 0) = 0
    rw [clear_high hx]
    rfl
  intro h
  have hc := LinearMap.mem_ker.mp (hz h)
  change (if x.testBit x.log2 then (1 : F) else 0) = 0 at hc
  rw [Nat.testBit_log2 hx] at hc
  exact one_ne_zero hc

private theorem go_cons (m x : ℕ) (ys : List ℕ) : go (m+1) (x :: ys) =
    if x = 0 then go m ys else go m (sweep x ys) + 1 := by
  change Bool.casesOn (motive := fun _ => ℕ) (Nat.beq x 0) (go m (sweep x ys) + 1) (go m ys) = _
  cases h : Nat.beq x 0 with
  | false =>
    have hn : x ≠ 0 := fun he => Bool.false_ne_true (h.symm.trans (Nat.beq_eq.mpr he))
    rw [ite_eq_right hn]
  | true => rw [ite_eq_left (Nat.beq_eq.mp h)]

private theorem go_eq (n m : ℕ) (xs : List ℕ) (hm : xs.length = m)
    (h : ∀ x ∈ xs, x < 2 ^ n) : go m xs = Module.finrank F (colsSpan n xs) := by
  induction m generalizing xs with
  | zero =>
    have hx := List.length_eq_zero_iff.mp hm
    subst xs
    change 0 = _
    have he : {v | v ∈ ([] : List ℕ).map (unpack n)} = (∅ : Set (Vec n)) := by ext v; simp
    rw [colsSpan, he, Submodule.span_empty, finrank_bot]
  | succ m ih =>
    cases xs with
    | nil => simp at hm
    | cons x ys =>
      have hy : ys.length = m := Nat.succ.inj hm
      obtain ⟨hxn, hys⟩ := List.forall_mem_cons.mp h
      rw [go_cons]
      split
      · next hx =>
        subst x
        rw [colsSpan_cons, unpack_zero, Submodule.span_zero_singleton, sup_bot_eq]
        exact ih ys hy hys
      · next hx =>
        have hlen : (sweep x ys).length = m := by rw [sweep_exec, sweepExec, List.length_map, hy]
        have hbound (z) (hz : z ∈ sweep x ys) : z < 2 ^ n := by
          rw [sweep_exec, sweepExec] at hz
          obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hz
          exact clear_bound hxn (hys _ hy')
        rw [span_sweep, Submodule.finrank_sup_span_singleton (pivot_not_mem hx hxn ys),
          ih (sweep x ys) hlen hbound]

end BitRank

open BitRank in
/-- Rang binärer Spalten in Bitdarstellung. Nullspalten werden übersprungen. -/
def bitRank (cols : List ℕ) : ℕ := go cols.length cols

/-- Der berechnete Rang ist die Dimension des von den entpackten
Spalten erzeugten Unterraums. -/
theorem bitRank_eq (n : ℕ) (cols : List ℕ) (h : ∀ x ∈ cols, x < 2 ^ n) :
    bitRank cols = Module.finrank F (Submodule.span F {v | v ∈ cols.map (unpack n)}) :=
  BitRank.go_eq n cols.length cols rfl h

end Gruppen2048.Binary
