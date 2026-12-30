module

public import Gruppen2048.CubicFoldMatrix
public import Gruppen2048.CubicCoeffBits
public import Gruppen2048.CubicRawSpan
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Elementare Parameterspalten

Zu einer Koordinate `j` von `L` und einem Platz `p` gehört der freie
Parametersatz, der nur in der Zeile `j` und nur beim Monom zum Platz `p`
den Eintrag eins hat. Diese Parametersätze erzeugen den ganzen
Parameterraum. Das Bild jeder linearen Abbildung auf den Parametern wird
daher von endlich vielen explizit bekannten Spalten erzeugt.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d i m : ℕ} {ps : Places} {L : Submodule F (Target d)}

/-! ### Definition und Einträge -/

/-- Der elementare Parametersatz zur Koordinate `j` und zum Platz `p`. -/
noncomputable def paramCol (hp : GoodPlaces d m ps) (j : Fin i) (p : Fin m) :
    Params d i :=
  fun l => if l = j then (coeffCodec hp).symm (unit p) else 0

/-- In der ausgezeichneten Zeile steht der Einheitsvektor zum Platz `p`. -/
theorem paramCol_of_eq (hp : GoodPlaces d m ps) {j l : Fin i} (p : Fin m)
    (h : l = j) :
    paramCol hp j p l = (coeffCodec hp).symm (unit p) := by
  unfold paramCol
  exact ite_eq_left h

/-- Alle anderen Zeilen verschwinden. -/
theorem paramCol_of_ne (hp : GoodPlaces d m ps) {j l : Fin i} (p : Fin m)
    (h : ¬ l = j) :
    paramCol hp j p l = 0 := by
  unfold paramCol
  exact ite_eq_right h

/-- Die Umkehrung der Kodierung hat am Platz `q` den Eintrag `v q`. -/
theorem paramCol_codec (hp : GoodPlaces d m ps) (v : Vec m) (q : Fin m) :
    toField ((coeffCodec hp).symm v (placesEquiv hp q)) = v q :=
  (coeffCodec_apply hp ((coeffCodec hp).symm v) q).symm.trans
    (congrFun ((coeffCodec hp).apply_symm_apply v) q)

/-- Die skalaren Einträge eines elementaren Parametersatzes. -/
theorem paramCol_entry (hp : GoodPlaces d m ps) (j l : Fin i) (p q : Fin m) :
    toField (paramCol hp j p l (placesEquiv hp q)) =
      if l = j then (unit p : Vec m) q else 0 := by
  by_cases hl : l = j
  · have h := congrFun (paramCol_of_eq hp p hl) (placesEquiv hp q)
    rw [ite_eq_left hl]
    exact (congrArg toField h).trans (paramCol_codec hp (unit p) q)
  · have h := congrFun (paramCol_of_ne hp p hl) (placesEquiv hp q)
    rw [ite_eq_right hl]
    exact (congrArg toField h).trans (map_zero toField)

/-! ### Zugehörige Koeffizienten und Zeilenwirkung -/

open scoped Classical in
/-- Die Koeffizienten zu einem elementaren Parametersatz sind nur beim
Monom zum Platz `p` von null verschieden und dort gleich dem Bild des
Einheitsvektors `unit j`. -/
theorem paramCol_array (hp : GoodPlaces d m ps) (B : Vec i ≃ₗ[F] L)
    (j : Fin i) (p : Fin m) (b : Pair d) :
    arrayOf B (paramCol hp j p) b =
      if b = placesEquiv hp p then (B (unit j)).val else 0 := by
  obtain ⟨q, rfl⟩ := (placesEquiv hp).surjective b
  refine (arrayOf_apply B _ _).trans ?_
  by_cases hq : q = p
  · have hu : (unit p : Vec m) q = 1 :=
      (array_unit_apply p q).trans (ite_eq_left hq.symm)
    have hv : (fun l : Fin i =>
        toField (paramCol hp j p l (placesEquiv hp q)) : Vec i) = unit j := by
      funext l
      refine (paramCol_entry hp j l p q).trans ?_
      by_cases hl : l = j
      · have hj : (unit j : Vec i) l = 1 :=
          (array_unit_apply j l).trans (ite_eq_left hl.symm)
        exact (ite_eq_left hl).trans (hu.trans hj.symm)
      · have hj : (unit j : Vec i) l = 0 :=
          (array_unit_apply j l).trans (ite_eq_right fun h => hl h.symm)
        exact (ite_eq_right hl).trans hj.symm
    have hpq : placesEquiv hp q = placesEquiv hp p :=
      congrArg (placesEquiv hp) hq
    rw [ite_eq_left hpq]
    exact congrArg (fun v : Vec i => (B v).val) hv
  · have hu : (unit p : Vec m) q = 0 :=
      (array_unit_apply p q).trans (ite_eq_right fun h => hq h.symm)
    have hv : (fun l : Fin i =>
        toField (paramCol hp j p l (placesEquiv hp q)) : Vec i) = 0 := by
      funext l
      refine (paramCol_entry hp j l p q).trans ?_
      by_cases hl : l = j
      · exact (ite_eq_left hl).trans hu
      · exact ite_eq_right hl
    have hpq : ¬ placesEquiv hp q = placesEquiv hp p :=
      fun h => hq ((placesEquiv hp).injective h)
    have h0 : (B (0 : Vec i)).val = (0 : Target d) := by
      have hz := map_zero B
      have hc := congrArg Subtype.val hz
      exact hc
    rw [ite_eq_right hpq]
    exact (congrArg (fun v : Vec i => (B v).val) hv).trans h0

/-- Die Zeilenwirkung eines elementaren Parametersatzes ist das Vielfache
des Einheitsvektors zum Platz `p` mit der Koordinate `j` der Quelle. -/
theorem paramCol_row (hp : GoodPlaces d m ps) (B : Vec i ≃ₗ[F] L)
    (j : Fin i) (p : Fin m) (u : Source L) :
    rowAction B (paramCol hp j p) u =
      sample B u j • (coeffCodec hp).symm (unit p) := by
  have h : (∑ l : Fin i, sample B u l • paramCol hp j p l) =
      sample B u j • paramCol hp j p j := by
    refine Finset.sum_eq_single j (fun l _ hl => ?_)
      (fun h => absurd (Finset.mem_univ j) h)
    exact (congrArg (fun c : Coeffs d => sample B u l • c)
      (paramCol_of_ne hp p hl)).trans (smul_zero _)
  rw [rowAction_apply]
  exact h.trans (congrArg (fun c : Coeffs d => sample B u j • c)
    (paramCol_of_eq hp p rfl))

/-! ### Zerlegung und Erzeugung des Bildes -/

/-- Die Teilsumme zur Koordinate `j` ist genau die Zeile `j` von `r`. -/
theorem paramCol_inner (hp : GoodPlaces d m ps) (r : Params d i)
    (j l : Fin i) :
    (∑ p : Fin m, coeffCodec hp (r j) p • paramCol hp j p) l =
      if l = j then r j else 0 := by
  have h1 : (∑ p : Fin m, coeffCodec hp (r j) p • paramCol hp j p) l =
      ∑ p : Fin m, (coeffCodec hp (r j) p • paramCol hp j p) l :=
    Finset.sum_apply _ _ _
  refine h1.trans ?_
  by_cases hl : l = j
  · have h2 : (∑ p : Fin m, (coeffCodec hp (r j) p • paramCol hp j p) l) =
        ∑ p : Fin m, coeffCodec hp (r j) p • (coeffCodec hp).symm (unit p) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      exact congrArg (fun c : Coeffs d => coeffCodec hp (r j) p • c)
        (paramCol_of_eq hp p hl)
    rw [ite_eq_left hl]
    exact h2.trans (sum_coord_unit (coeffCodec hp) (r j))
  · rw [ite_eq_right hl]
    refine Finset.sum_eq_zero fun p _ => ?_
    exact (congrArg (fun c : Coeffs d => coeffCodec hp (r j) p • c)
      (paramCol_of_ne hp p hl)).trans (smul_zero _)

/-- Jeder Parametersatz ist eine Linearkombination der elementaren. -/
theorem paramCol_sum (hp : GoodPlaces d m ps) (r : Params d i) :
    ∑ j : Fin i, ∑ p : Fin m, coeffCodec hp (r j) p • paramCol hp j p = r := by
  funext l
  have h1 : (∑ j : Fin i, ∑ p : Fin m,
      coeffCodec hp (r j) p • paramCol hp j p) l =
      ∑ j : Fin i, (∑ p : Fin m,
        coeffCodec hp (r j) p • paramCol hp j p) l :=
    Finset.sum_apply _ _ _
  have h2 : (∑ j : Fin i, (∑ p : Fin m,
      coeffCodec hp (r j) p • paramCol hp j p) l) =
      (∑ p : Fin m, coeffCodec hp (r l) p • paramCol hp l p) l := by
    refine Finset.sum_eq_single l (fun j _ hj => ?_)
      (fun h => absurd (Finset.mem_univ l) h)
    exact (paramCol_inner hp r j l).trans (ite_eq_right fun h => hj h.symm)
  exact h1.trans (h2.trans ((paramCol_inner hp r l l).trans (ite_eq_left rfl)))

/-- Das Bild jeder linearen Abbildung auf den Parametern wird von den
Bildern der elementaren Parametersätze erzeugt. -/
theorem paramCol_range {W : Type} [AddCommGroup W] [Module F W]
    (hp : GoodPlaces d m ps) (T : Params d i →ₗ[F] W) :
    LinearMap.range T =
      Submodule.span F {w : W | ∃ (j : Fin i) (p : Fin m),
        T (paramCol hp j p) = w} := by
  apply le_antisymm
  · intro w hw
    obtain ⟨r, rfl⟩ := LinearMap.mem_range.mp hw
    rw [← paramCol_sum hp r, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, p, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro w ⟨j, p, rfl⟩
    exact LinearMap.mem_range.mpr ⟨paramCol hp j p, rfl⟩

/-! ### Dimension des Parameterraums -/

/-- Der Parameterraum hat die Dimension `i * m`. -/
theorem paramCol_dim (hp : GoodPlaces d m ps) :
    Module.finrank F (Params d i) = i * m := by
  have h1 : Module.finrank F (Params d i) =
      Module.finrank F (Fin i → Vec m) :=
    LinearEquiv.finrank_eq
      (LinearEquiv.piCongrRight fun _ : Fin i => coeffCodec hp)
  have h2 : Module.finrank F (Fin i → Vec m) =
      ∑ _j : Fin i, Module.finrank F (Vec m) :=
    Module.finrank_pi_fintype F
  have h3 : Module.finrank F (Vec m) = m := Module.finrank_fin_fun F
  rw [h1, h2, h3]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Gruppen2048.Binary.Third.Pairing.Fold
