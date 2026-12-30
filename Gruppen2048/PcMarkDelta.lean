module

public import Gruppen2048.PcNormal

/-!
# Die freien Bits einer Änderung der Hebungen

Zu jedem Einheitsvektor werden seine Relationsbits über den ursprünglichen
n Bits angefügt. Die so erweiterten Vektoren beschreiben den Graphen von
`delta`. Vektoren in diesem Graphen unterhalb von 2ⁿ sind genau die Elemente
des Kerns. Eine einzige Elimination liefert eine Schranke für alle diese
Vektoren gleichzeitig.
-/

@[expose] public section

namespace Gruppen2048.PC

namespace MarkDelta

open Normalization

def graph (rs : Code) (x : ℕ) : ℕ :=
  (delta rs x <<< rs.length) ^^^ x

private theorem graph_xor (rs : Code) (x y : ℕ) :
    graph rs (x ^^^ y) = graph rs x ^^^ graph rs y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [graph,delta_xor,Nat.testBit_xor,Nat.testBit_shiftLeft]
  cases decide (i ≥ rs.length) <;> simp only [Bool.false_and,Bool.true_and,Bool.false_xor]
  exact (show ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d))
    by decide) _ _ _ _

private theorem toggle {a x : ℕ} {as : List ℕ} (hm : x ∈ combos (a :: as)) :
    a ^^^ x ∈ combos (a :: as) := by
  rw [mem_combos_cons] at hm ⊢
  rcases hm with hm | ⟨y,hy,rfl⟩
  · exact Or.inr ⟨x,hm,rfl⟩
  · rw [kernel_xor_cancel]
    exact Or.inl hy

/-- Gibt es im Intervall [d,n) keinen Pivot, so kann dort auch kein
Vektor des aufgespannten Raums sein höchstes gesetztes Bit haben. -/
theorem bound {gs : List ℕ} {m n d x : ℕ} (hl : gs.length = m)
    (ht : ∀ i ∈ pivotList m gs, i < d ∨ n ≤ i)
    (hm : x ∈ combos gs) (hx : x < 2 ^ n) : x < 2 ^ d := by
  induction m generalizing gs x with
  | zero =>
    have he := List.length_eq_zero_iff.mp hl
    have hh : x = 0 := by simpa [he,combos] using hm
    rw [hh]
    exact Nat.two_pow_pos _
  | succ m ih =>
    cases gs with
    | nil => contradiction
    | cons a as =>
      rw [List.length_cons,Nat.succ.injEq] at hl
      rw [pivotList] at ht
      split at ht
      next h =>
        subst a
        exact ih hl ht (by simpa [mem_combos_cons] using hm) hx
      next ha =>
        obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp ht
        have hlen : (as.map (elim a.log2 a)).length = m := by rw [List.length_map,hl]
        cases hbit : x.testBit a.log2 with
        | false =>
          exact ih hlen ht ((mem_elim ha as x).mpr ⟨hm,hbit⟩) hx
        | true =>
          have hn : a.log2 < n := by
            by_contra! h
            have hh := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) h))
            rw [hbit] at hh
            contradiction
          have hd : a.log2 < d := hp.resolve_right (Nat.not_le.mpr hn)
          have hu := (mem_elim ha as (a ^^^ x)).mpr
            ⟨toggle hm, by rw [Nat.testBit_xor,Nat.testBit_log2 ha,hbit]; rfl⟩
          have hh := ih hlen ht hu (Nat.xor_lt_two_pow ((Nat.log2_lt ha).mp hn) hx)
          rw [← kernel_xor_cancel a x]
          exact Nat.xor_lt_two_pow ((Nat.log2_lt ha).mp hd) hh

theorem mem_graph {rs : Code} {c : ℕ} (hc : c < 2 ^ rs.length) (hz : delta rs c = 0) :
    c ∈ combos ((kernelBasis rs.length).map (graph rs)) := by
  rw [combos_map _ (by simp [graph]) (graph_xor rs)]
  exact List.mem_map.mpr ⟨c,(mem_combos_kernelBasis _ _).mpr hc,by simp [graph,hz]⟩

end MarkDelta

/-- Prüfung einer oberen Schranke für alle normierungserhaltenden Änderungen. -/
def deltaCheck (rs : Code) (d : ℕ) : Bool :=
  (Normalization.pivotList rs.length ((kernelBasis rs.length).map (MarkDelta.graph rs))).all
    (fun i => decide (i < d ∨ rs.length ≤ i))

theorem deltaCheck_lt {rs : Code} {d c : ℕ} (ht : deltaCheck rs d = true)
    (hc : c < 2 ^ rs.length) (hz : delta rs c = 0) : c < 2 ^ d := by
  simp only [deltaCheck,List.all_eq_true,decide_eq_true_eq] at ht
  exact MarkDelta.bound (by simp [kernelBasis]) ht (MarkDelta.mem_graph hc hz) hc

end Gruppen2048.PC
