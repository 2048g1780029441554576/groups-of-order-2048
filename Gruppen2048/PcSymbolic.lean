module

public import Gruppen2048.PcRuleTests
public import Gruppen2048.PcCentralBit
public import Gruppen2048.PcKernel
public import Gruppen2048.PcValid

/-!
Der Test aller symbolischen Relationen umfasst sämtliche Belegungen der
Erweiterungsbits. Lineare Elimination liefert Erzeuger der Lösungsliste.
-/

@[expose] public section

namespace Gruppen2048.PC

open Extension Tests

variable {rs ss : Code}

theorem schecks_iff (hb : Bounded rs) (hs : Bounded ss) (u off b : ℕ)
    (xs : List Sym) (hx : ∀ a ∈ xs, a.base < 2 ^ rs.length) (hl : xs.length = ss.length) :
    holds b (schecks (smul rs u) ss off xs) ↔
      checks (mul (liftCode rs (b >>> u))) (liftCode ss (b >>> off))
        (extended rs.length b xs) = true := by
  induction ss generalizing xs off with
  | nil =>
    have ex : xs = [] := List.eq_nil_of_length_eq_zero hl
    subst xs
    simp [schecks, extended, values, checks, liftCode, mul_last_sq, eval]
  | cons r ss ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      rw [List.forall_mem_cons] at hx
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [Bounded] at hs
      have hq : (Sym.mk r.sq (2^off)).base < 2 ^ xs.length := by rw [hl]; exact hs.2.2.1
      have hi := simages_bdd hs.2.2.2 (off+1)
      have hi' : ∀ y ∈ simages r.images (off+1), y.base < 2 ^ xs.length := by rw [hl]; exact hi
      have hlen : xs.length = (simages r.images (off+1)).length := by simp [hl, hs.2.1]
      have ht := square_test hb u b hx.2 hq hx.1
      have ht' := rules_test hb u b hx.2 hi' hlen hx.1
      dsimp only at ht ht'
      rw [schecks, ht, Tests.append, ht', ih hs.1 _ _ hx.2 hl]
      have hv : extended rs.length b (x::xs) = x.value rs.length b :: extended rs.length b xs := rfl
      have he : putImages ss.length r.images (b >>> off >>> 1) =
          values ss.length b (simages r.images (off+1)) ++ [2 ^ ss.length] := by
        rw [← Nat.shiftRight_add]
        exact (simages_value _ _ _ _).symm
      rw [hv, liftCode, checks, hl, Sym.value_unit, hs.2.1, Nat.shiftRight_add]
      have hz := eval_last (rs := rs) (b >>> u) (values rs.length b xs)
      simp only [values, List.length_map, hl] at hz
      simp only [putRow, he, Bool.and_eq_true, beq_iff_eq, extended, List.map_append,
        List.map_singleton, hz, values,
        mul_last_comm hb _ _ (Sym.value_lt hx.1 b), List.append_cancel_right_eq]
      tauto

theorem stepTests_iff {r : Row} (hb : Bounded (r :: rs)) (off b : ℕ) :
    holds b (stepTests r rs off) ↔
      okStep (putRow rs.length r (b >>> off))
        (liftCode rs (b >>> (off+(rs.length+1)))) = true := by
  rw [Bounded] at hb
  let imgs := simages r.images (off+1)
  let q := Sym.mk r.sq (2^off)
  let u := off + (rs.length+1)
  have hl : imgs.length = rs.length := by simp [imgs, hb.2.1]
  have hx : ∀ a ∈ imgs, a.base < 2 ^ rs.length := simages_bdd hb.2.2.2 _
  have hq : q.base < 2 ^ rs.length := hb.2.2.1
  have he : putImages rs.length r.images (b >>> off >>> 1) = extended rs.length b imgs := by
    rw [← Nat.shiftRight_add]
    exact (simages_value _ _ _ _).symm
  have hv : q.value rs.length b = putWord rs.length r.sq (b >>> off) := Sym.value_unit _ _ _ _
  have hc : (values rs.length b imgs).length = rs.length := by rw [values, List.length_map, hl]
  have hz : eval (mul (liftCode rs (b >>> u))) (extended rs.length b imgs) (2 ^ rs.length) =
      2 ^ rs.length := by
    simpa only [hc, extended] using eval_last (rs := rs) (b >>> u) (values rs.length b imgs)
  have ht := action_test hb.1 u b hx hl hq
  dsimp only at ht
  unfold stepTests
  dsimp only
  rw [Tests.cons (seval_lt hb.1 u imgs q hx) hq, Tests.append, ht,
    schecks_iff hb.1 hb.1 u u b imgs hx hl, seval_value hb.1 u b imgs q hx (by rw [hl]; exact hq), hl]
  change eval _ (extended rs.length b imgs) _ = _ ∧ _ ↔ _
  have hy : putWord rs.length r.sq (b >>> off) < 2 ^ (rs.length+1) :=
    (putWord_ok _ _ _).lt hb.2.2.1
  simp only [okStep, putRow, he, hv, Bool.and_eq_true, beq_iff_eq, liftCode_length, List.range_succ]
  have hm (f : ℕ → ℕ) : (extended rs.length b imgs).map f =
      (values rs.length b imgs).map f ++ [f (2 ^ rs.length)] := by
    rw [extended, List.map_append, List.map_singleton]
  unfold u at hz
  simp only [hm, List.map_append, List.map_singleton, hz,
    mul_last_comm hb.1 _ _ hy, List.append_cancel_right_eq]
  tauto

theorem extTests_iff (hb : Bounded rs) (off b : ℕ) :
    holds b (extTests rs off) ↔ ok (liftCode rs (b >>> off)) = true := by
  induction rs generalizing off with
  | nil => exact iff_of_true (Tests.nil _) (by rfl)
  | cons r rs ih =>
    rw [extTests, Tests.append, stepTests_iff hb, ih hb.1, liftCode, ok, Bool.and_eq_true,
      hb.2.1, Nat.shiftRight_add, and_comm]

end Gruppen2048.PC
