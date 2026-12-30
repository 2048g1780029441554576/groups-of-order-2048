module

public import Gruppen2048.CubicYSum

/-!
# Abgleich der mittleren Schichten

Ein Basiswechsel `P` der Quelle überführt den Zeilenraum der mittleren Schicht
von `s` genau dann in den von `s'`, wenn es einen linearen Automorphismus `Q`
des Ziels mit `Q (quad s x) = quad s' (P x)` gibt. Dieser Automorphismus ist
eindeutig bestimmt, weil die Werte von `quad s` das Ziel erzeugen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

/-- Die Projektion auf die `i`-te Koordinate, aufgefasst mit Ziel `Vec 1`. -/
def middleMatchRow (i : Fin e) : Vec e →ₗ[F] Vec 1 where
  toFun v := fun _ => v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Eine Familie von Zeilen wird zu einer linearen Abbildung zusammengesetzt. -/
def middleMatchGlue (U : Fin e → (Vec e →ₗ[F] Vec 1)) : Vec e →ₗ[F] Vec e where
  toFun v := fun i => U i v 0
  map_add' v w := by
    funext i
    exact congrFun (map_add (U i) v w) 0
  map_smul' c v := by
    funext i
    exact congrFun (map_smul (U i) c v) 0

/-- Die transportierte Zeile, ausgewertet an einem transportierten Punkt. -/
theorem middleMatch_diag (s : Family d e) (P : Vec d ≃ₗ[F] Vec d)
    (U : Vec e →ₗ[F] Vec 1) (x : Vec d) :
    diag (changeCoeffs P 1 (middleMap s U)) (P x) = U (quad s x) :=
  (changeColumns_diag P 1 (middleMap s U) x).trans
    ((scalarEquiv_triv 1 _).trans (middle_diag s U x))

/-- Lineare Abbildungen sind durch ihre Werte auf dem Bild von `quad s`
eindeutig bestimmt. -/
theorem middleMatch_ext {k : ℕ} (s : Family d e) (A B : Vec e →ₗ[F] Vec k)
    (h : ∀ x, A (quad s x) = B (quad s x)) : A = B := by
  have ht : AddSubgroup.closure (Set.range (quad s)) ≤
      (A - B).toAddMonoidHom.ker := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨x, rfl⟩
    change A (quad s x) - B (quad s x) = 0
    exact sub_eq_zero.mpr (h x)
  rw [quad_span] at ht
  exact LinearMap.ext fun x => sub_eq_zero.mp (ht (AddSubgroup.mem_top x))

/-- Eine lineare Abbildung, die `quad s` mit `quad s'` verträglich macht,
ist surjektiv, denn ihr Bild enthält alle Werte von `quad s'`. -/
theorem middleMatch_surjective (s s' : Family d e) (P : Vec d ≃ₗ[F] Vec d)
    (Q : Vec e →ₗ[F] Vec e) (h : ∀ x, Q (quad s x) = quad s' (P x)) :
    Function.Surjective Q := by
  have ht : AddSubgroup.closure (Set.range (quad s')) ≤
      Q.toAddMonoidHom.range := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨y, rfl⟩
    have hy : Q (quad s (P.symm y)) = quad s' y := by
      rw [h, LinearEquiv.apply_symm_apply]
    exact SetLike.mem_coe.mpr
      (AddMonoidHom.mem_range.mpr ⟨quad s (P.symm y), hy⟩)
  rw [quad_span] at ht
  intro v
  obtain ⟨w, hw⟩ := AddMonoidHom.mem_range.mp (ht (AddSubgroup.mem_top v))
  exact ⟨w, hw⟩

/-- Eine verträgliche lineare Abbildung ist bereits ein Automorphismus:
Auf einem endlichen Raum folgt die Injektivität aus der Surjektivität. -/
theorem middleMatch_equiv (s s' : Family d e) (P : Vec d ≃ₗ[F] Vec d)
    (Q : Vec e →ₗ[F] Vec e) (h : ∀ x, Q (quad s x) = quad s' (P x)) :
    ∃ R : Vec e ≃ₗ[F] Vec e, ∀ x, R (quad s x) = quad s' (P x) := by
  have hs : Function.Surjective Q := middleMatch_surjective s s' P Q h
  have hi : Function.Injective Q := Finite.injective_iff_surjective.mpr hs
  refine ⟨LinearEquiv.ofBijective Q ⟨hi, hs⟩, ?_⟩
  intro x
  exact h x

/-- Der Transport einer mit `Q` zurückgezogenen Zeile von `s` ist die
entsprechende Zeile von `s'`. -/
theorem middleMatch_transport (s s' : Family d e) (P : Vec d ≃ₗ[F] Vec d)
    (Q : Vec e ≃ₗ[F] Vec e) (hQ : ∀ x, Q (quad s x) = quad s' (P x))
    (U : Vec e →ₗ[F] Vec 1) :
    changeCoeffs P 1 (middleMap s (U.comp Q.toLinearMap)) = middleMap s' U := by
  apply diag_injective
  funext y
  have h1 := middleMatch_diag s P (U.comp Q.toLinearMap) (P.symm y)
  rw [LinearEquiv.apply_symm_apply] at h1
  have h2 : U (Q (quad s (P.symm y))) = U (quad s' y) := by
    rw [hQ, LinearEquiv.apply_symm_apply]
  exact h1.trans (h2.trans (middle_diag s' U y).symm)

/-- Die mittleren Zeilenräume entsprechen sich unter `P` genau dann, wenn die
quadratischen Abbildungen durch einen Automorphismus des Ziels verbunden sind. -/
theorem middle_match_iff (s s' : Family d e) (P : Vec d ≃ₗ[F] Vec d) :
    (middleSpace s).map (changeCoeffs P 1) = middleSpace s' ↔
      ∃ Q : Vec e ≃ₗ[F] Vec e, ∀ x, Q (quad s x) = quad s' (P x) := by
  constructor
  · intro h
    -- Jede Koordinatenzeile von `s'` stammt von einer Zeile von `s`.
    have hr : ∀ i : Fin e, ∃ U : Vec e →ₗ[F] Vec 1,
        changeCoeffs P 1 (middleMap s U) = middleMap s' (middleMatchRow i) := by
      intro i
      have hm : middleMap s' (middleMatchRow i) ∈
          (middleSpace s).map (changeCoeffs P 1) := by
        rw [h]
        exact LinearMap.mem_range_self (middleMap s') (middleMatchRow i)
      obtain ⟨a, haS, ha⟩ := Submodule.mem_map.mp hm
      obtain ⟨U, hU⟩ := LinearMap.mem_range.mp haS
      refine ⟨U, ?_⟩
      rw [hU]
      exact ha
    choose U hU using hr
    -- Die gefundenen Zeilen bilden zusammen die gesuchte Abbildung.
    refine middleMatch_equiv s s' P (middleMatchGlue U) ?_
    intro x
    funext i
    have h1 : diag (changeCoeffs P 1 (middleMap s (U i))) (P x) =
        diag (middleMap s' (middleMatchRow i)) (P x) := by
      rw [hU i]
    have hx : U i (quad s x) = middleMatchRow i (quad s' (P x)) :=
      (middleMatch_diag s P (U i) x).symm.trans
        (h1.trans (middle_diag s' (middleMatchRow i) (P x)))
    exact congrFun hx 0
  · rintro ⟨Q, hQ⟩
    apply Submodule.ext
    intro a
    constructor
    · intro ha
      obtain ⟨b, hb, hba⟩ := Submodule.mem_map.mp ha
      obtain ⟨U, hU⟩ := LinearMap.mem_range.mp hb
      have hc : (U.comp Q.symm.toLinearMap).comp Q.toLinearMap = U := by
        apply LinearMap.ext
        intro v
        change U (Q.symm (Q v)) = U v
        rw [LinearEquiv.symm_apply_apply]
      have ht := middleMatch_transport s s' P Q hQ (U.comp Q.symm.toLinearMap)
      rw [hc, hU] at ht
      exact LinearMap.mem_range.mpr
        ⟨U.comp Q.symm.toLinearMap, ht.symm.trans hba⟩
    · intro ha
      obtain ⟨V, hV⟩ := LinearMap.mem_range.mp ha
      exact Submodule.mem_map.mpr
        ⟨middleMap s (V.comp Q.toLinearMap),
          LinearMap.mem_range_self (middleMap s) (V.comp Q.toLinearMap),
          (middleMatch_transport s s' P Q hQ V).trans hV⟩

/-- Der Automorphismus des Ziels ist durch `P` eindeutig bestimmt. -/
theorem middle_match_unique (s s' : Family d e) (P : Vec d ≃ₗ[F] Vec d)
    (Q R : Vec e ≃ₗ[F] Vec e)
    (hQ : ∀ x, Q (quad s x) = quad s' (P x))
    (hR : ∀ x, R (quad s x) = quad s' (P x)) : Q = R := by
  have h : Q.toLinearMap = R.toLinearMap :=
    middleMatch_ext s Q.toLinearMap R.toLinearMap
      fun x => (hQ x).trans (hR x).symm
  exact LinearEquiv.ext fun v => LinearMap.congr_fun h v

/-- Fassung des Abgleichs mit eindeutiger Existenz. -/
theorem middle_match_iff_unique (s s' : Family d e) (P : Vec d ≃ₗ[F] Vec d) :
    (middleSpace s).map (changeCoeffs P 1) = middleSpace s' ↔
      ∃! Q : Vec e ≃ₗ[F] Vec e, ∀ x, Q (quad s x) = quad s' (P x) := by
  constructor
  · intro h
    obtain ⟨Q, hQ⟩ := (middle_match_iff s s' P).mp h
    exact ⟨Q, hQ, fun R hR => middle_match_unique s s' P R Q hR hQ⟩
  · intro h
    exact (middle_match_iff s s' P).mpr h.exists

end Gruppen2048.Binary.Third
