module

public import Gruppen2048.CubicBlockBits

/-!
# Koeffizientenspalten als Bitvektoren

Eine Liste `ps` von Plätzen mit `GoodPlaces d m ps` nummeriert die Monome
vom Grad zwei. Dadurch wird jede skalarwertige Koeffizientenspalte linear und
umkehrbar zu einem Vektor der Länge `m`. Die Einheitsvektoren entsprechen
dabei genau den Produkten der Koordinatenformen.

Der Typ `Coeffs d` ist hier überall als `Pair d → Vec 1` ausgeschrieben.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {m d : ℕ}

/-- Die Koeffizientenspalten als Vektoren in der Reihenfolge der Plätze. -/
noncomputable def coeffCodec {ps : Places} (h : GoodPlaces d m ps) :
    (Pair d → Vec 1) ≃ₗ[F] Vec m where
  toFun c := fun p => toField (c (placesEquiv h p))
  map_add' := by
    intro a b
    funext p
    exact map_add toField (a (placesEquiv h p)) (b (placesEquiv h p))
  map_smul' := by
    intro t a
    funext p
    exact map_smul toField t (a (placesEquiv h p))
  invFun v := fun q => fromField (v ((placesEquiv h).symm q))
  left_inv := by
    intro c
    funext q i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact congrFun (congrArg c ((placesEquiv h).apply_symm_apply q)) 0
  right_inv := by
    intro v
    funext p
    exact congrArg v ((placesEquiv h).symm_apply_apply p)

/-- Der Eintrag zum Platz `p` ist der Koeffizient des zugehörigen Monoms. -/
theorem coeffCodec_apply {ps : Places} (h : GoodPlaces d m ps)
    (c : Pair d → Vec 1) (p : Fin m) :
    coeffCodec h c p = toField (c (placesEquiv h p)) := rfl

/-- Die Umkehrabbildung liest den Eintrag am Platz des Monoms ab. -/
theorem coeffCodec_symm_apply {ps : Places} (h : GoodPlaces d m ps)
    (v : Vec m) (q : Pair d) :
    (coeffCodec h).symm v q = fromField (v ((placesEquiv h).symm q)) := rfl

/-- Einheitsvektoren entsprechen den Produkten der Koordinatenformen. -/
theorem coeffCodec_unit {ps : Places} (h : GoodPlaces d m ps) (p : Fin m) :
    (coeffCodec h).symm (unit p) =
      productCol (coordForm (placesEquiv h p).val.1)
        (coordForm (placesEquiv h p).val.2) := by
  apply diag_injective
  funext x
  rw [diag_productCol]
  change (∑ q : Pair d, (x q.val.1 * x q.val.2) •
    fromField (unit p ((placesEquiv h).symm q))) = _
  rw [Fintype.sum_eq_single (placesEquiv h p)]
  · -- Der Summand zum Platz `p` liefert das gesuchte Produkt.
    funext i
    change x (placesEquiv h p).val.1 * x (placesEquiv h p).val.2 *
        (if p = (placesEquiv h).symm (placesEquiv h p) then (1 : F) else 0) =
      x (placesEquiv h p).val.1 * x (placesEquiv h p).val.2
    rw [ite_eq_left ((placesEquiv h).symm_apply_apply p).symm, mul_one]
  · -- Alle übrigen Summanden verschwinden.
    intro q hq
    have hne : p ≠ (placesEquiv h).symm q := by
      intro hp
      exact hq (((placesEquiv h).apply_symm_apply q).symm.trans
        (congrArg (placesEquiv h) hp.symm))
    funext i
    change x q.val.1 * x q.val.2 *
      (if p = (placesEquiv h).symm q then (1 : F) else 0) = (0 : F)
    rw [ite_eq_right hne, mul_zero]

/-- Das Produkt der Koordinatenformen zum Platz `p` wird zum Einheitsvektor. -/
theorem coeffCodec_productCol {ps : Places} (h : GoodPlaces d m ps) (p : Fin m) :
    coeffCodec h (productCol (coordForm (placesEquiv h p).val.1)
      (coordForm (placesEquiv h p).val.2)) = unit p := by
  rw [← coeffCodec_unit h p]
  exact (coeffCodec h).apply_symm_apply (unit p)

/-- Die Koeffizienten der Koordinatenprodukte sind Kroneckersymbole. -/
theorem toField_productCol {ps : Places} (h : GoodPlaces d m ps) (p r : Fin m) :
    toField (productCol (coordForm (placesEquiv h p).val.1)
      (coordForm (placesEquiv h p).val.2) (placesEquiv h r)) =
      if p = r then 1 else 0 :=
  congrFun (coeffCodec_productCol h p) r

/-- Die Umkehrabbildung als Linearkombination der Koordinatenprodukte. -/
theorem coeffCodec_symm_sum {ps : Places} (h : GoodPlaces d m ps) (v : Vec m) :
    (coeffCodec h).symm v =
      ∑ p : Fin m, v p • productCol (coordForm (placesEquiv h p).val.1)
        (coordForm (placesEquiv h p).val.2) := by
  refine (productCol_sum ((coeffCodec h).symm v)).trans
    (((placesEquiv h).sum_comp _).symm.trans ?_)
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp : toField ((coeffCodec h).symm v (placesEquiv h p)) = v p :=
    congrFun ((coeffCodec h).apply_symm_apply v) p
  change toField ((coeffCodec h).symm v (placesEquiv h p)) •
    productCol (coordForm (placesEquiv h p).val.1)
      (coordForm (placesEquiv h p).val.2) = _
  rw [hp]

end Gruppen2048.Binary.Third.Pairing
