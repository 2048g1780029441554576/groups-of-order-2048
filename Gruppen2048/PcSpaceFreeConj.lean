module

public import Gruppen2048.PcSpaceAvoid
public import Gruppen2048.PcSpaceConj

/-!
# Konjugationsinvarianz der Beiträge freier Spalten

Die Anzahl der Fixpunkte unter den Spalten, die einen verbotenen Raum
vermeiden, hängt vom Basiswechsel des Definitionsraums nur über dessen
Konjugationsklasse ab. Eine Voraussetzung an den Basiswechsel des
Zielraums ist dafür nicht nötig, insbesondere muss er den verbotenen
Raum nicht erhalten. Die innere Summe lässt sich daher über eine
zertifizierte Repräsentantenliste berechnen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Der Kern des Differenzoperators besteht genau aus den Abbildungen,
die die beiden Basiswechsel miteinander verflechten. -/
theorem mem_difference_ker {d k : ℕ} (g : BasisChange d) (b : BasisChange k)
    (f : Columns d k) :
    f ∈ (difference g b).ker ↔ ∀ x : Vec k, g (f x) = f (b x) := by
  rw [LinearMap.mem_ker]
  change g.toLinearMap.comp f - f.comp b.toLinearMap = 0 ↔ _
  rw [sub_eq_zero]
  exact ⟨fun h x => LinearMap.congr_fun h x, fun h => LinearMap.ext h⟩

/-- Das Vorschalten eines inversen Basiswechsels ist eine Bijektion
auf dem Raum der Spalten. -/
noncomputable def columnsPrecomp {d k : ℕ} (s : BasisChange k) :
    Columns d k ≃ Columns d k where
  toFun f := f.comp s.symm.toLinearMap
  invFun f := f.comp s.toLinearMap
  left_inv := by
    intro f
    apply LinearMap.ext
    intro x
    change f (s.symm (s x)) = f x
    rw [s.symm_apply_apply]
  right_inv := by
    intro f
    apply LinearMap.ext
    intro x
    change f (s (s.symm x)) = f x
    rw [s.apply_symm_apply]

/-- Das Vermeiden des verbotenen Raums ist unabhängig von der Basis des
Definitionsraums. -/
theorem avoids_columnsPrecomp {d k : ℕ} (K : Plane d) (s : BasisChange k)
    (f : Columns d k) :
    Avoids K f ↔ Avoids K (columnsPrecomp s f) := by
  constructor
  · intro h x hx
    have e : s.symm x = 0 := h (s.symm x) hx
    exact s.symm.injective (e.trans (map_zero s.symm).symm)
  · intro h x hx
    have hy : (columnsPrecomp s f) (s x) ∈ K := by
      change f (s.symm (s x)) ∈ K
      rw [s.symm_apply_apply]
      exact hx
    have e : s x = 0 := h (s x) hy
    exact s.injective (e.trans (map_zero s).symm)

/-- Das Vorschalten überführt die Fixpunktgleichung zu einem Basiswechsel
in die Fixpunktgleichung zu dem konjugierten Basiswechsel. -/
theorem difference_ker_columnsPrecomp {d k : ℕ} (g : BasisChange d)
    (b s : BasisChange k) (f : Columns d k) :
    f ∈ (difference g b).ker ↔
      columnsPrecomp s f ∈ (difference g (s * b * s⁻¹)).ker := by
  refine (mem_difference_ker g b f).trans (Iff.trans ?_
    (mem_difference_ker g (s * b * s⁻¹) (columnsPrecomp s f)).symm)
  constructor
  · intro h x
    change g (f (s.symm x)) = f (s.symm (s (b (s.symm x))))
    rw [s.symm_apply_apply]
    exact h (s.symm x)
  · intro h x
    have e := h (s x)
    change g (f (s.symm (s x))) = f (s.symm (s (b (s.symm (s x))))) at e
    simp only [LinearEquiv.symm_apply_apply] at e
    exact e

/-- Der Beitrag der freien Spalten ist im Basiswechsel des Definitionsraums
konjugationsinvariant, und zwar für jeden Basiswechsel des Zielraums. -/
theorem freeTerm_isConj {d k : ℕ} (K : Plane d) (g : BasisChange d)
    {b b' : BasisChange k} (h : IsConj b b') :
    freeTerm K g b = freeTerm K g b' := by
  obtain ⟨s, rfl⟩ := isConj_iff.mp h
  unfold freeTerm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (columnsPrecomp s) ?_
  intro f
  exact and_congr (avoids_columnsPrecomp K s f)
    (difference_ker_columnsPrecomp g b s f)

/-- Innere Summe der freien Beiträge zu einem festen Basiswechsel des
Zielraums. -/
noncomputable def freeInner {d : ℕ} (K : Plane d) (g : BasisChange d) (k : ℕ) : ℕ :=
  letI := bases k
  ∑ b : BasisChange k, freeTerm K g b

/-- Die innere Summe der freien Beiträge ist eine gewichtete Summe über
Klassenvertreter. -/
theorem freeInner_reps {d k : ℕ} (K : Plane d) (g : BasisChange d)
    {xs : List (BasisChange k × ℕ)} (hx : ClassList xs) :
    freeInner K g k = (xs.map (fun x => x.2 * freeTerm K g x.1)).sum := by
  letI := bases k
  change (∑ b : BasisChange k, freeTerm K g b) = _
  exact hx.sum_eq (fun b => freeTerm K g b)
    (fun _ _ h => freeTerm_isConj K g h)

end Gruppen2048.Binary.Space
