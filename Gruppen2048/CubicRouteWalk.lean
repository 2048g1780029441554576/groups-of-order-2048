module

public import Gruppen2048.CubicRoutes

/-!
# Wege aus zulässigen Zügen

Ein Weg ist eine Folge von Nummern in einer Liste geprüfter Züge. Jeder Zug
kodiert einen Basiswechsel aus dem Zentralisator von P zusammen mit seinen
dualen Spalten. Das Abarbeiten eines Weges auf der Kennzahl einer Linearform
ist deshalb der Rückzug entlang eines einzigen Basiswechsels, der ebenfalls
mit P vertauscht.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Route

variable {d : ℕ} {P : First d} {xs : List ℕ} {moves : List Move}

/-- Der Rückzug entlang der Identität ändert eine Linearform nicht. -/
theorem pull_one (l : Covec d) : pullForm (1 : First d) l = l := by
  apply LinearMap.ext
  intro x
  have h1 : (1 : First d) x = x := rfl
  have h : (1 : First d).symm x = x :=
    (1 : First d).injective (((1 : First d).apply_symm_apply x).trans h1.symm)
  change l ((1 : First d).symm x) = l x
  exact congrArg (fun v : Vec d => l v) h

/-- Der Rückzug entlang eines Produkts ist die Hintereinanderausführung
der beiden Rückzüge. -/
theorem pull_mul (R Q : First d) (l : Covec d) :
    pullForm (R * Q) l = pullForm R (pullForm Q l) := by
  apply LinearMap.ext
  intro x
  have h1 : R (Q (Q.symm (R.symm x))) = x :=
    (congrArg (fun v : Vec d => R v) (Q.apply_symm_apply (R.symm x))).trans
      (R.apply_symm_apply x)
  have h2 : (R * Q) (Q.symm (R.symm x)) = x := h1
  have h : (R * Q).symm x = Q.symm (R.symm x) :=
    (R * Q).injective (((R * Q).apply_symm_apply x).trans h2.symm)
  change l ((R * Q).symm x) = l (Q.symm (R.symm x))
  exact congrArg (fun v : Vec d => l v) h

/-- Die Boolesche Prüfung eines Zuges zerfällt in die Güte der Matrix,
die Prüfung der dualen Spalten und die Prüfung der Vertauschbarkeit. -/
theorem goodMove_split {z : Move} (h : goodMove d xs z = true) :
    GoodMatrix d z.1 ∧ dualCheck d z.1 z.2 = true ∧
      commuteCheck d xs z.1 = true := by
  unfold goodMove at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨eq_of_beq h1, ?_, eq_of_beq h3⟩, h4, h5⟩
  intro c hc
  have hb : decide (c < 2^d) = true := List.all_eq_true.mp h2 c hc
  exact of_decide_eq_true hb

/-- Ein geprüfter Zug wirkt auf den Kennzahlen als Rückzug entlang eines
Basiswechsels aus dem Zentralisator von P. -/
theorem goodMove_ok (hx : Encodes P xs) {z : Move}
    (h : goodMove d xs z = true) :
    ∃ R : First d, P * R = R * P ∧
      ∀ l : Covec d, applyBits z.2 (covecCode l) = covecCode (pullForm R l) := by
  obtain ⟨hg, hd, hc⟩ := goodMove_split h
  have hR : Encodes (decode d z.1 : First d) z.1 := decode_encodes hg
  exact ⟨decode d z.1, commuteCheck_ok hx hR hc,
    fun l => DualColumns.apply (dualCheck_ok hR hd) l⟩

/-- Eine gültige Nummer bezeichnet einen Zug der Liste. -/
theorem move_mem {j : ℕ} (h : j < moves.length) : moves[j]! ∈ moves := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h,
    Option.getD_some]
  exact List.getElem_mem h

/-- Der leere Weg lässt jede Kennzahl fest. -/
theorem walk_nil (moves : List Move) (x : ℕ) : walk moves [] x = x := by
  simp only [walk]

/-- Der erste Zug eines Weges wird zuletzt angewendet. -/
theorem walk_cons (moves : List Move) (j : ℕ) (js : Path) (x : ℕ) :
    walk moves (j :: js) x = applyBits (moves[j]!).2 (walk moves js x) := by
  simp only [walk]

/-- Ein Weg aus geprüften Zügen wirkt auf den Kennzahlen der Linearformen
als Rückzug entlang eines Basiswechsels, der mit P vertauscht. -/
theorem walk_ok (hx : Encodes P xs)
    (hm : moves.all (goodMove d xs) = true) {js : Path}
    (hj : js.all (fun j => decide (j < moves.length)) = true) :
    ∃ Q : First d, P * Q = Q * P ∧
      ∀ l : Covec d, walk moves js (covecCode l) = covecCode (pullForm Q l) := by
  induction js with
  | nil =>
    -- Zum leeren Weg gehört die Identität.
    refine ⟨1, (mul_one P).trans (one_mul P).symm, fun l => ?_⟩
    exact (walk_nil moves (covecCode l)).trans
      (congrArg (fun f : Covec d => covecCode f) (pull_one l).symm)
  | cons j js ih =>
    rw [List.all_cons, Bool.and_eq_true] at hj
    obtain ⟨h1, h2⟩ := hj
    have h1' : decide (j < moves.length) = true := h1
    have h0 : j < moves.length := of_decide_eq_true h1'
    have hz : goodMove d xs (moves[j]!) = true :=
      List.all_eq_true.mp hm _ (move_mem h0)
    obtain ⟨R, hR, hr⟩ := goodMove_ok hx hz
    obtain ⟨Q, hQ, hq⟩ := ih h2
    refine ⟨R * Q, ?_, fun l => ?_⟩
    · -- Der Zentralisator von P ist unter Produkten abgeschlossen.
      calc
        P * (R * Q) = (P * R) * Q := (mul_assoc P R Q).symm
        _ = (R * P) * Q := congrArg (fun S : First d => S * Q) hR
        _ = R * (P * Q) := mul_assoc R P Q
        _ = R * (Q * P) := congrArg (fun S : First d => R * S) hQ
        _ = (R * Q) * P := (mul_assoc R Q P).symm
    · -- Erst wirkt der Restweg, danach der Zug mit der Nummer j.
      calc
        walk moves (j :: js) (covecCode l) =
            applyBits (moves[j]!).2 (walk moves js (covecCode l)) :=
          walk_cons moves j js (covecCode l)
        _ = applyBits (moves[j]!).2 (covecCode (pullForm Q l)) :=
          congrArg (fun n : ℕ => applyBits (moves[j]!).2 n) (hq l)
        _ = covecCode (pullForm R (pullForm Q l)) := hr (pullForm Q l)
        _ = covecCode (pullForm (R * Q) l) :=
          congrArg (fun f : Covec d => covecCode f) (pull_mul R Q l).symm

end Gruppen2048.Binary.Third.Pairing.Route
