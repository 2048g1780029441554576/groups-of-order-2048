module

public import Gruppen2048.CubicRawBasis

/-! Das Bild der Rohabbildung wird von den Bildern der Speichen auf den
Koordinatenvektoren erzeugt. Dazu wird jede lineare Abbildung zuerst nach
Einheitsvektoren der Quelle und dann nach Koordinaten des Ziels zerlegt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {k m : ℕ}

/-- Die Speiche an der Stelle `i` als lineare Abbildung in ihrem Wert. -/
noncomputable def spokeLinear (i : Fin k) : V →ₗ[F] (Vec k →ₗ[F] V) where
  toFun v := spoke i v
  map_add' v w := by
    refine LinearMap.ext fun x => ?_
    change x i • (v + w) = x i • v + x i • w
    exact smul_add (x i) v w
  map_smul' c v := by
    refine LinearMap.ext fun x => ?_
    change x i • (c • v) = c • (x i • v)
    exact smul_comm (x i) c v

/-- Jede lineare Abbildung ist die Summe ihrer Speichen. -/
theorem sum_spoke_unit (X : Vec k →ₗ[F] V) :
    ∑ i : Fin k, spoke i (X (unit i)) = X := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.sum_apply]
  change ∑ i : Fin k, x i • X (unit i) = X x
  calc
    ∑ i : Fin k, x i • X (unit i) = X (∑ i : Fin k, x i • unit i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul X (x i) (unit i)).symm
    _ = X x := by rw [vec_units]

/-- Koordinatenzerlegung eines Vektors bezüglich `C`. -/
theorem sum_coord_unit (C : V ≃ₗ[F] Vec m) (v : V) :
    ∑ p : Fin m, C v p • C.symm (unit p) = v := by
  calc
    ∑ p : Fin m, C v p • C.symm (unit p) =
        C.symm (∑ p : Fin m, C v p • unit p) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ =>
        (map_smul C.symm (C v p) (unit p)).symm
    _ = C.symm (C v) := by rw [vec_units]
    _ = v := C.symm_apply_apply v

/-- Koordinatenzerlegung einer einzelnen Speiche. -/
theorem sum_coord_spoke (C : V ≃ₗ[F] Vec m) (i : Fin k) (v : V) :
    ∑ p : Fin m, C v p • spoke i (C.symm (unit p)) = spoke i v := by
  calc
    ∑ p : Fin m, C v p • spoke i (C.symm (unit p)) =
        spokeLinear (V := V) i (∑ p : Fin m, C v p • C.symm (unit p)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ =>
        (map_smul (spokeLinear (V := V) i) (C v p) (C.symm (unit p))).symm
    _ = spokeLinear (V := V) i v := by rw [sum_coord_unit]
    _ = spoke i v := rfl

/-- Vollständige Zerlegung einer linearen Abbildung in elementare Speichen. -/
theorem sum_sum_spoke (C : V ≃ₗ[F] Vec m) (X : Vec k →ₗ[F] V) :
    ∑ i : Fin k, ∑ p : Fin m,
      C (X (unit i)) p • spoke i (C.symm (unit p)) = X := by
  calc
    ∑ i : Fin k, ∑ p : Fin m, C (X (unit i)) p • spoke i (C.symm (unit p)) =
        ∑ i : Fin k, spoke i (X (unit i)) :=
      Finset.sum_congr rfl fun i _ => sum_coord_spoke C i (X (unit i))
    _ = X := sum_spoke_unit X

/-- Das Bild jeder linearen Abbildung auf dem Raum der linearen Abbildungen
wird von den Bildern der elementaren Speichen erzeugt. -/
theorem range_eq_span_spoke {W : Type} [AddCommGroup W] [Module F W]
    (C : V ≃ₗ[F] Vec m) (L : (Vec k →ₗ[F] V) →ₗ[F] W) :
    LinearMap.range L =
    Submodule.span F {D : W | ∃ (i : Fin k) (p : Fin m),
      L (spoke i (C.symm (unit p))) = D} := by
  apply le_antisymm
  · intro D hD
    obtain ⟨X, rfl⟩ := LinearMap.mem_range.mp hD
    rw [← sum_sum_spoke C X, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, p, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro D ⟨i, p, rfl⟩
    exact LinearMap.mem_range.mpr ⟨spoke i (C.symm (unit p)), rfl⟩

/-- Das Bild der Rohabbildung ohne Einschränkungsblock wird von den Bildern
der elementaren Speichen erzeugt. -/
theorem raw_span (C : V ≃ₗ[F] Vec m) (f : V →ₗ[F] V) (A : First k) (x : Vec k) :
    LinearMap.range (raw f A (0 : Vec 0 →ₗ[F] Vec k) x) =
    Submodule.span F {D : Blocks k V | ∃ (i : Fin k) (p : Fin m),
      raw f A (0 : Vec 0 →ₗ[F] Vec k) x (spoke i (C.symm (unit p))) = D} :=
  range_eq_span_spoke C (raw f A (0 : Vec 0 →ₗ[F] Vec k) x)

end Gruppen2048.Binary.Third.Pairing
