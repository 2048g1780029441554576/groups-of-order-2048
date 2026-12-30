module

public import Gruppen2048.CubicLineBits

/-!
# Prüfung der dualen Spalten

Die Liste `xs` kodiert die Spalten eines Basiswechsels P. Die Prüfung
`dualCheck d xs gs` stellt fest, dass P die Zeilen von `gs` auf die
Einheitsvektoren abbildet. Damit sind diese Zeilen die Spalten der Inversen
von P, und die Einträge von `gs` sind die Kennzahlen der zurückgezogenen
Koordinatenformen. Die Anwendung von `gs` auf die Kennzahl einer Linearform
berechnet deshalb die Kennzahl ihres Rückzugs.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {d : ℕ}

/-- Die Boolesche Prüfung zerfällt in Länge, Schranke und Zeilengleichungen. -/
theorem dualCheck_split {xs gs : List ℕ} (h : dualCheck d xs gs = true) :
    gs.length = d ∧ (∀ c ∈ gs, c < 2^d) ∧
    ∀ i : ℕ, i < d →
      applyBits xs (pack (fun c : ℕ => c.testBit i) gs) = 2^i := by
  unfold dualCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨eq_of_beq h1, ?_, ?_⟩
  · intro c hc
    have hb : decide (c < 2^d) = true := List.all_eq_true.mp h2 c hc
    exact of_decide_eq_true hb
  · intro i hi
    have hb : (applyBits xs (pack (fun c : ℕ => c.testBit i) gs) == 2^i) = true :=
      List.all_eq_true.mp h3 i (List.mem_range.mpr hi)
    exact eq_of_beq hb

/-- Die Zeile i von `gs` ist das Urbild des Einheitsvektors i unter P. -/
theorem dualCheck_symm_unit {P : First d} {xs gs : List ℕ} (hx : Encodes P xs)
    (h : dualCheck d xs gs = true) (i : Fin d) :
    P.symm (unit i) = unpack d (pack (fun c : ℕ => c.testBit i.val) gs) := by
  have hp := (hx.apply (pack (fun c : ℕ => c.testBit i.val) gs)).symm
  rw [(dualCheck_split h).2.2 i.val i.isLt, unpack_pow] at hp
  exact P.injective ((P.apply_symm_apply (unit i)).trans hp.symm)

/-- Eine bestandene Prüfung liefert die Spalten des dualen Operators. -/
theorem dualCheck_ok {P : First d} {xs gs : List ℕ} (hx : Encodes P xs)
    (h : dualCheck d xs gs = true) : DualColumns P gs := by
  obtain ⟨hl, hb, _⟩ := dualCheck_split h
  refine ⟨hl, hb, fun j => ?_⟩
  have hj : j.val < gs.length := by
    rw [hl]
    exact j.isLt
  have hm : gs[j.val]! ∈ gs := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      Option.getD_some]
    exact List.getElem_mem hj
  apply unpack_inj (k := d) (hb _ hm) (covec_bound _)
  funext i
  -- Bit i der Spalte j ist Bit j der Zeile i.
  have h1 : unpack d (gs[j.val]!) i =
      unpack d (pack (fun c : ℕ => c.testBit i.val) gs) j := by
    change (if (gs[j.val]!).testBit i.val then (1 : F) else 0) =
      if (pack (fun c : ℕ => c.testBit i.val) gs).testBit j.val
        then (1 : F) else 0
    rw [pack_bit _ hj]
  -- Der Rückzug der Koordinatenform liest eine Koordinate des Urbilds ab.
  have h2 : pullForm P (coordForm j) (unit i) = P.symm (unit i) j := rfl
  have h3 : P.symm (unit i) j =
      unpack d (pack (fun c : ℕ => c.testBit i.val) gs) j :=
    congrFun (dualCheck_symm_unit hx h i) j
  exact h1.trans (h3.symm.trans (h2.symm.trans
    (covec_unpack (pullForm P (coordForm j)) i).symm))

/-- Der Wert einer Linearform als Summe über die Koordinatenformen. -/
theorem covec_apply_coordSum (l : Covec d) (x : Vec d) :
    l x = ∑ i : Fin d, l (unit i) * coordForm i x := by
  calc
    l x = (∑ i : Fin d, l (unit i) • coordForm i : Covec d) x :=
      congrArg (fun f : Covec d => f x) (covec_eq_sum l)
    _ = ∑ i : Fin d, (l (unit i) • coordForm i : Covec d) x := by
      rw [LinearMap.sum_apply]
    _ = ∑ i : Fin d, l (unit i) * coordForm i x :=
      Finset.sum_congr rfl fun _ _ => rfl

/-- Die dualen Spalten berechnen den Rückzug jeder Linearform. -/
theorem DualColumns.apply {P : First d} {gs : List ℕ} (h : DualColumns P gs)
    (l : Covec d) :
    applyBits gs (covecCode l) = covecCode (pullForm P l) := by
  apply unpack_inj (k := d) (applyBits_lt h.2.1 _) (covec_bound _)
  funext j
  calc
    unpack d (applyBits gs (covecCode l)) j =
        (∑ i : Fin d, unpack d (covecCode l) i • unpack d (gs[i.val]!)) j :=
      congrFun (unpack_applyBits h.1 (covecCode l)) j
    _ = ∑ i : Fin d, l (unit i) * coordForm i (P.symm (unit j)) := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h0 : (unpack d (covecCode l) i • unpack d (gs[i.val]!)) j =
          unpack d (covecCode l) i * unpack d (gs[i.val]!) j := rfl
      have h1 : unpack d (covecCode l) i = l (unit i) := covec_unpack l i
      have h2 : unpack d (gs[i.val]!) j =
          pullForm P (coordForm i) (unit j) :=
        (congrArg (fun n : ℕ => unpack d n j) (h.2.2 i)).trans
          (covec_unpack (pullForm P (coordForm i)) j)
      have h3 : pullForm P (coordForm i) (unit j) =
          coordForm i (P.symm (unit j)) := rfl
      exact h0.trans (congrArg₂ (fun a b : F => a * b) h1 (h2.trans h3))
    _ = l (P.symm (unit j)) := (covec_apply_coordSum l (P.symm (unit j))).symm
    _ = pullForm P l (unit j) := rfl
    _ = unpack d (covecCode (pullForm P l)) j :=
      (covec_unpack (pullForm P l) j).symm

end Gruppen2048.Binary.Third.Pairing
