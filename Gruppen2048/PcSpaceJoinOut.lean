module

public import Gruppen2048.PcSpaceLiftBits
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Das Zusammenfügen der Ausgabeblöcke als lineare Abbildung

Die Abbildung `joinOut` fügt die sechs Blöcke einer Ausgabe zu einem
einzigen Vektor zusammen. Sie ist linear und injektiv. Daher ändert sie
den Rang einer linearen Abbildung nach `LiftOut d` nicht.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Die vorderen Koordinaten eines zusammengefügten Vektors. -/
theorem joinOutAux_left {n m : ℕ} (a : Vec n) (b : Vec m) (j : Fin n) :
    joinVec a b (Fin.castAdd m j) = a j :=
  Fin.append_left a b j

/-- Die hinteren Koordinaten eines zusammengefügten Vektors. -/
theorem joinOutAux_right {n m : ℕ} (a : Vec n) (b : Vec m) (j : Fin m) :
    joinVec a b (Fin.natAdd n j) = b j :=
  Fin.append_right a b j

/-- Das Zusammenfügen zweier Blöcke ist additiv. -/
theorem joinOutAux_add {n m : ℕ} (a a' : Vec n) (b b' : Vec m) :
    joinVec (a + a') (b + b') = joinVec a b + joinVec a' b' := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h : a j + a' j =
        joinVec a b (Fin.castAdd m j) + joinVec a' b' (Fin.castAdd m j) := by
      rw [joinOutAux_left a b j, joinOutAux_left a' b' j]
    exact (joinOutAux_left (a + a') (b + b') j).trans h
  · have h : b j + b' j =
        joinVec a b (Fin.natAdd n j) + joinVec a' b' (Fin.natAdd n j) := by
      rw [joinOutAux_right a b j, joinOutAux_right a' b' j]
    exact (joinOutAux_right (a + a') (b + b') j).trans h

/-- Das Zusammenfügen zweier Blöcke ist mit Skalaren verträglich. -/
theorem joinOutAux_smul {n m : ℕ} (c : F) (a : Vec n) (b : Vec m) :
    joinVec (c • a) (c • b) = c • joinVec a b := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h : c • a j = c • joinVec a b (Fin.castAdd m j) := by
      rw [joinOutAux_left a b j]
    exact (joinOutAux_left (c • a) (c • b) j).trans h
  · have h : c • b j = c • joinVec a b (Fin.natAdd n j) := by
      rw [joinOutAux_right a b j]
    exact (joinOutAux_right (c • a) (c • b) j).trans h

/-- Ein zusammengefügter Vektor bestimmt seine beiden Blöcke. -/
theorem joinOutAux_inj {n m : ℕ} {a a' : Vec n} {b b' : Vec m}
    (h : joinVec a b = joinVec a' b') : a = a' ∧ b = b' := by
  constructor
  · funext j
    have e := congrFun h (Fin.castAdd m j)
    exact (joinOutAux_left a b j).symm.trans (e.trans (joinOutAux_left a' b' j))
  · funext j
    have e := congrFun h (Fin.natAdd n j)
    exact (joinOutAux_right a b j).symm.trans (e.trans (joinOutAux_right a' b' j))

/-- `joinOut` ist additiv. -/
theorem joinOut_add {d : ℕ} (x y : LiftOut d) :
    joinOut (x + y) = joinOut x + joinOut y := by
  have h :
      joinVec (joinVec (x.2 0 + y.2 0) (x.1 0 + y.1 0))
        (joinVec (joinVec (x.2 1 + y.2 1) (x.1 1 + y.1 1))
          (joinVec (x.2 2 + y.2 2) (x.1 2 + y.1 2))) =
      joinVec (joinVec (x.2 0) (x.1 0))
        (joinVec (joinVec (x.2 1) (x.1 1)) (joinVec (x.2 2) (x.1 2))) +
      joinVec (joinVec (y.2 0) (y.1 0))
        (joinVec (joinVec (y.2 1) (y.1 1)) (joinVec (y.2 2) (y.1 2))) := by
    simp only [joinOutAux_add]
  exact h

/-- `joinOut` ist mit Skalaren verträglich. -/
theorem joinOut_smul {d : ℕ} (c : F) (x : LiftOut d) :
    joinOut (c • x) = c • joinOut x := by
  have h :
      joinVec (joinVec (c • x.2 0) (c • x.1 0))
        (joinVec (joinVec (c • x.2 1) (c • x.1 1))
          (joinVec (c • x.2 2) (c • x.1 2))) =
      c • joinVec (joinVec (x.2 0) (x.1 0))
        (joinVec (joinVec (x.2 1) (x.1 1)) (joinVec (x.2 2) (x.1 2))) := by
    simp only [joinOutAux_smul]
  exact h

/-- Das Zusammenfügen aller Ausgabeblöcke als lineare Abbildung. -/
noncomputable def joinOutLinear (d : ℕ) : LiftOut d →ₗ[F] Vec (outSize d) where
  toFun := joinOut
  map_add' x y := joinOut_add x y
  map_smul' c x := joinOut_smul c x

/-- Die lineare Abbildung stimmt definitionsgemäß mit `joinOut` überein. -/
@[simp]
theorem joinOutLinear_apply (d : ℕ) (y : LiftOut d) :
    joinOutLinear d y = joinOut y :=
  rfl

/-- Aus dem zusammengefügten Vektor lassen sich alle Blöcke zurückgewinnen. -/
theorem joinOut_inj (d : ℕ) : Function.Injective (joinOutLinear d) := by
  intro x y h
  have h' :
      joinVec (joinVec (x.2 0) (x.1 0))
        (joinVec (joinVec (x.2 1) (x.1 1)) (joinVec (x.2 2) (x.1 2))) =
      joinVec (joinVec (y.2 0) (y.1 0))
        (joinVec (joinVec (y.2 1) (y.1 1)) (joinVec (y.2 2) (y.1 2))) := h
  -- Zuerst werden die drei großen Blöcke getrennt.
  obtain ⟨h0, h12⟩ := joinOutAux_inj (n := d + 3) (m := (d + 3) + (d + 3)) h'
  obtain ⟨h1, h2⟩ := joinOutAux_inj (n := d + 3) (m := d + 3) h12
  -- Danach zerfällt jeder Block in seine beiden Anteile.
  obtain ⟨a0, b0⟩ := joinOutAux_inj (n := d) (m := 3) h0
  obtain ⟨a1, b1⟩ := joinOutAux_inj (n := d) (m := 3) h1
  obtain ⟨a2, b2⟩ := joinOutAux_inj (n := d) (m := 3) h2
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · exact b0
    · exact b1
    · exact b2
  · fin_cases i
    · exact a0
    · exact a1
    · exact a2

/-- Das Zusammenfügen der Ausgabe erhält den Rang jeder linearen Abbildung. -/
theorem joinOut_rank {d : ℕ} {V : Type} [AddCommGroup V] [Module F V]
    (L : V →ₗ[F] LiftOut d) :
    Module.finrank F (LinearMap.range L) =
      Module.finrank F (LinearMap.range ((joinOutLinear d).comp L)) := by
  rw [LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective (joinOutLinear d) (joinOut_inj d)
    (LinearMap.range L)).finrank_eq

end Gruppen2048.Binary.Space
