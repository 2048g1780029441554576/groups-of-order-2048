module

public import Gruppen2048.CubicFoldCarrier
public import Gruppen2048.CubicFilterLift

/-! Ist der beschränkte Rang einer Liste gleich ihrer Länge, so bilden ihre
Einträge eine Basis des erzeugten Unterraums. Die zugehörige Rahmung schickt
den `j`-ten Einheitsvektor auf den `j`-ten Eintrag der Liste. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

/-- Das Bild der Linearkombinationen der Einträge ist der erzeugte Unterraum. -/
theorem basisAt_range (d : ℕ) (us : List ℕ) :
    LinearMap.range (liftCombine (basisAt d us)) = carrier d us := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [carrier_range]
    change ∑ j, x j • basisAt d us j ∈ Submodule.span F (Set.range (basisAt d us))
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [carrier_range]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change basisAt d us j ∈ LinearMap.range (liftCombine (basisAt d us))
    exact LinearMap.mem_range.mpr
      ⟨(Pi.single j 1 : Fin us.length → F), liftCombine_single (basisAt d us) j⟩

/-- Bei vollem Rang sind die Einträge linear unabhängig: Nach dem Rangsatz
ist der Kern der Linearkombinationen null. -/
theorem basisAt_injective (d : ℕ) (us : List ℕ)
    (h : boundedRank (d+1) us = us.length) :
    Function.Injective (liftCombine (basisAt d us)) := by
  have hn : Module.finrank F (LinearMap.range (liftCombine (basisAt d us))) +
      Module.finrank F (LinearMap.ker (liftCombine (basisAt d us))) =
        Module.finrank F (Vec us.length) :=
    LinearMap.finrank_range_add_finrank_ker (liftCombine (basisAt d us))
  have hr : Module.finrank F (LinearMap.range (liftCombine (basisAt d us))) =
      us.length := by
    rw [basisAt_range, ← carrier_rank d us, h]
  have hv : Module.finrank F (Vec us.length) = us.length :=
    Module.finrank_fin_fun F
  have hz : Module.finrank F (LinearMap.ker (liftCombine (basisAt d us))) = 0 := by
    omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)

/-- Die Rahmung des erzeugten Unterraums durch die Einträge der Liste. -/
noncomputable def carrierFrame (d : ℕ) (us : List ℕ)
    (h : boundedRank (d+1) us = us.length) :
    Vec us.length ≃ₗ[F] (carrier d us) :=
  (LinearEquiv.ofInjective (liftCombine (basisAt d us)) (basisAt_injective d us h)).trans
    (LinearEquiv.ofEq _ _ (basisAt_range d us))

/-- Die Rahmung wertet Linearkombinationen der Einträge aus. -/
theorem carrierFrame_val (d : ℕ) (us : List ℕ)
    (h : boundedRank (d+1) us = us.length) (x : Vec us.length) :
    (carrierFrame d us h x).val = liftCombine (basisAt d us) x := rfl

/-- Ein Vektor mit den Koordinaten des `j`-ten Einheitsvektors wird auf den
`j`-ten Eintrag der Liste abgebildet. -/
theorem carrierFrame_word (d : ℕ) (us : List ℕ)
    (h : boundedRank (d+1) us = us.length) (j : Fin us.length) (x : Vec us.length)
    (hx : ∀ l : Fin us.length, x l = if j = l then (1 : F) else 0) :
    unpack (d+1) us[j.val]! = targetMap d (carrierFrame d us h x).val := by
  have hs : x = (Pi.single j 1 : Fin us.length → F) := by
    funext l
    rw [hx l]
    by_cases hl : j = l
    · subst hl
      rw [ite_eq_left rfl, Pi.single_eq_same]
    · have hl' : l ≠ j := fun e => hl e.symm
      rw [ite_eq_right hl, Pi.single_eq_of_ne hl']
  rw [basisAt_unpack d us j, carrierFrame_val, hs, liftCombine_single]

/-- Bei vollem Rang besitzt der erzeugte Unterraum eine Rahmung, deren
Basisvektoren genau durch die Einträge der Liste kodiert werden. -/
theorem carrier_basis (d : ℕ) (us : List ℕ)
    (h : boundedRank (d+1) us = us.length) :
    ∃ B : Vec us.length ≃ₗ[F] (carrier d us), BasisWords B us := by
  refine ⟨carrierFrame d us h, ?_⟩
  exact fun j => carrierFrame_word d us h j _ (fun _ => rfl)

end Gruppen2048.Binary.Third.Pairing.Fold
