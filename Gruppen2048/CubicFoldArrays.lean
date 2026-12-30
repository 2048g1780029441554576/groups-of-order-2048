module

public import Gruppen2048.CubicFoldSystem

/-! Parametrisierung der quadratischen Koeffizienten mit Werten in `L`.
Nach Wahl von Koordinaten auf `L` wird das lineare System der Zählformel
auf freie Parameter zurückgezogen, ohne dass sich die Dimension ändert. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d i : ℕ} {L : Submodule F (Target d)}

/-! ### Zerlegung nach Einheitsvektoren -/

/-- Die Einträge der Einheitsvektoren. -/
theorem array_unit_apply (j l : Fin i) :
    (unit j : Vec i) l = if j = l then 1 else 0 := rfl

/-- Jeder Vektor ist die Summe seiner Einträge mal Einheitsvektoren. -/
theorem array_unit_sum (v : Vec i) :
    v = ∑ j : Fin i, v j • (unit j : Vec i) := by
  funext l
  have h1 : (∑ j : Fin i, v j • (unit j : Vec i)) l =
      ∑ j : Fin i, (v j • (unit j : Vec i)) l := Finset.sum_apply _ _ _
  have h2 : ∑ j : Fin i, (v j • (unit j : Vec i)) l =
      (v l • (unit l : Vec i)) l := by
    refine Finset.sum_eq_single l (fun j _ hj => ?_)
      (fun h => absurd (Finset.mem_univ l) h)
    change v j * (unit j : Vec i) l = 0
    rw [array_unit_apply, if_neg hj, mul_zero]
  have h3 : (v l • (unit l : Vec i)) l = v l := by
    change v l * (unit l : Vec i) l = v l
    rw [array_unit_apply, if_pos rfl, mul_one]
  exact (h1.trans (h2.trans h3)).symm

/-- Eine lineare Abbildung ist durch die Bilder der Einheitsvektoren
bestimmt. -/
theorem array_linear_sum {M : Type*} [AddCommMonoid M] [Module F M]
    (f : Vec i →ₗ[F] M) (v : Vec i) :
    f v = ∑ j : Fin i, v j • f (unit j) :=
  calc
    f v = f (∑ j : Fin i, v j • (unit j : Vec i)) :=
      congrArg f (array_unit_sum v)
    _ = ∑ j : Fin i, f (v j • (unit j : Vec i)) := map_sum f _ _
    _ = ∑ j : Fin i, v j • f (unit j) :=
      Finset.sum_congr rfl fun j _ => map_smul f (v j) (unit j)

/-! ### Die Parametrisierung -/

/-- Freie Parameter: zu jeder Koordinate von `L` ein Koeffizientensatz. -/
abbrev Params (d i : ℕ) := Fin i → Coeffs d

/-- Die Koeffizienten mit Werten in `L` zu gegebenen Parametern. -/
noncomputable def arrayOf (B : Vec i ≃ₗ[F] L) : Params d i →ₗ[F] ArrayQ d where
  toFun r p := (B (fun j => toField (r j p))).val
  map_add' r s := by
    funext p
    have h : (fun j => toField ((r + s) j p) : Vec i) =
        (fun j => toField (r j p) : Vec i) + (fun j => toField (s j p) : Vec i) :=
      funext fun j => map_add toField (r j p) (s j p)
    have hb := (congrArg B h).trans (map_add B _ _)
    have hc := congrArg Subtype.val hb
    exact hc
  map_smul' c r := by
    funext p
    have h : (fun j => toField ((c • r) j p) : Vec i) =
        c • (fun j => toField (r j p) : Vec i) :=
      funext fun j => map_smul toField c (r j p)
    have hb := (congrArg B h).trans (map_smul B c _)
    have hc := congrArg Subtype.val hb
    exact hc

/-- Die definierende Formel der Parametrisierung. -/
theorem arrayOf_apply (B : Vec i ≃ₗ[F] L) (r : Params d i) (p : Pair d) :
    arrayOf B r p = (B (fun j => toField (r j p))).val := rfl

/-- Die Werte als Linearkombination der Bilder der Einheitsvektoren. -/
theorem arrayOf_sum (B : Vec i ≃ₗ[F] L) (r : Params d i) (p : Pair d) :
    arrayOf B r p = ∑ j : Fin i, toField (r j p) • (B (unit j)).val := by
  have h := array_linear_sum (L.subtype.comp B.toLinearMap)
    (fun j => toField (r j p))
  exact h

/-- Verschiedene Parameter liefern verschiedene Koeffizienten. -/
theorem arrayOf_injective (B : Vec i ≃ₗ[F] L) :
    Function.Injective (arrayOf B) := by
  intro r s h
  funext j p
  have hp : (B (fun l => toField (r l p))).val =
      (B (fun l => toField (s l p))).val := congrFun h p
  have hv : (fun l => toField (r l p) : Vec i) = (fun l => toField (s l p) : Vec i) :=
    B.injective (Subtype.ext hp)
  have hj : toField (r j p) = toField (s j p) := congrFun hv j
  exact toField_inj hj

/-- Alle Werte liegen in `L`. -/
theorem arrayOf_mem (B : Vec i ≃ₗ[F] L) (r : Params d i) (p : Pair d) :
    arrayOf B r p ∈ L :=
  (B (fun j => toField (r j p))).property

/-- Ausdrückliche Parameter zu vorgegebenen Werten in `L`. -/
theorem arrayOf_lift (B : Vec i ≃ₗ[F] L) (x : Pair d → L) :
    arrayOf B (fun j p => fromField (B.symm (x p) j)) = fun p => (x p).val := by
  funext p
  have hv : (fun j => toField (fromField (B.symm (x p) j)) : Vec i) =
      B.symm (x p) := funext fun _ => rfl
  have hb := (congrArg B hv).trans (B.apply_symm_apply (x p))
  have hc := congrArg Subtype.val hb
  exact hc

/-- Das Bild besteht genau aus den Koeffizienten mit Werten in `L`. -/
theorem arrayOf_range (B : Vec i ≃ₗ[F] L) (a : ArrayQ d) :
    a ∈ LinearMap.range (arrayOf B) ↔ ∀ p, a p ∈ L := by
  constructor
  · intro ha p
    obtain ⟨r, hr⟩ := LinearMap.mem_range.mp ha
    rw [← hr]
    exact arrayOf_mem B r p
  · intro h
    have hl := arrayOf_lift B (fun p => (⟨a p, h p⟩ : L))
    exact LinearMap.mem_range.mpr ⟨_, hl⟩

/-! ### Das zurückgezogene System -/

/-- Die Parameter, deren Koeffizienten das lineare System lösen. -/
noncomputable def valid (P : First d) (B : Vec i ≃ₗ[F] L) :
    Submodule F (Params d i) :=
  (solutions P L).comap (arrayOf B)

/-- Zulässige Parameter sind genau die Lösungen der Gleichungen. -/
theorem mem_valid (P : First d) (B : Vec i ≃ₗ[F] L) (r : Params d i) :
    r ∈ valid P B ↔ equations P L (arrayOf B r) :=
  mem_solutions P L (arrayOf B r)

/-- Die Parametrisierung, eingeschränkt auf die Lösungsräume. -/
noncomputable def validMap (P : First d) (B : Vec i ≃ₗ[F] L) :
    valid P B →ₗ[F] solutions P L :=
  ((arrayOf B).domRestrict (valid P B)).codRestrict (solutions P L)
    (fun r => r.property)

/-- Jede Lösung besitzt genau einen zulässigen Parametersatz. -/
theorem validMap_bijective (P : First d) (B : Vec i ≃ₗ[F] L) :
    Function.Bijective (validMap P B) := by
  constructor
  · intro r s h
    have hv : arrayOf B r.val = arrayOf B s.val := congrArg Subtype.val h
    exact Subtype.ext (arrayOf_injective B hv)
  · intro a
    -- Die letzte Gleichung besagt, dass alle Werte in `L` liegen.
    have hL : ∀ p, a.val p ∈ L := ((mem_solutions P L a.val).mp a.property).2.2
    obtain ⟨r, hr⟩ := LinearMap.mem_range.mp ((arrayOf_range B a.val).mpr hL)
    have hm : r ∈ valid P B := by
      change arrayOf B r ∈ solutions P L
      rw [hr]
      exact a.property
    exact ⟨⟨r, hm⟩, Subtype.ext hr⟩

/-- Der Raum der zulässigen Parameter hat die Dimension der Familie. -/
theorem valid_rank (P : First d) (B : Vec i ≃ₗ[F] L) :
    Module.finrank F (valid P B) = Module.finrank F (family P L) :=
  (LinearEquiv.ofBijective (validMap P B) (validMap_bijective P B)).finrank_eq.trans
    (solutions_rank P L)

end Gruppen2048.Binary.Third.Pairing.Fold
