module

public import Gruppen2048.QuarticFlatPilot

/-! Interpretation of the pilot as a sum over all invertible maps.
The three probes use X+1, X²+1 and X²+X+1. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

variable {d m : ℕ} {ps : Places}

noncomputable def contribution (g : BasisChange d) :=
  fixed g (1 : BasisChange 1) *
    marks (2 ^ probeNullity g (coefficients [true]))
      (2 ^ probeNullity g (coefficients [true,false]))
      (2 ^ probeNullity g (coefficients [true,true]))

theorem contribution_conj (g h : BasisChange d) (hc : IsConj g h) :
    contribution g = contribution h := by
  simp only [contribution,fixed_isConj hc (IsConj.refl _),probeNullity_isConj hc]

theorem one_encodes : Encodes (1 : BasisChange 1) [1] := by
  refine ⟨rfl,by decide +kernel,fun i => ?_⟩
  have he : i = 0 := Subsingleton.elim _ _
  rw [he]
  exact (unpack_pow (0 : Fin 1)).symm

theorem scalar_eq {g : List ℕ} (hg : GoodMatrix d g) (hp : GoodPlaces d m ps)
    (hs : (substitute d ps g).length = m ∧ ∀ x ∈ substitute d ps g, x < 2 ^ m) :
    2 ^ (m - bitRank (system m (substitute d ps g) [1])) =
      fixed (decode d g) (1 : BasisChange 1) := by
  have he := decode_encodes hg
  have ht : [1].map (spread m 1) = [1] := by simp [spread]
  have hb := one_encodes.spread_eq m
  rw [ht] at hb
  have hh := system_nullity (k := 1) _ _ (placesEquiv hp) _ [1] hs.1 rfl hs.2
    (by simp) (substitute_eq hp he) hb
  rw [mul_one] at hh
  rw [hh,fixed_eq_pow]
  rfl

theorem cell_eq {g : List ℕ} (hg : GoodMatrix d g) (hp : GoodPlaces d m ps)
    (hs : (substitute d ps g).length = m ∧ ∀ x ∈ substitute d ps g, x < 2 ^ m) :
    cell d m g (substitute d ps g) = contribution (decode d g) := by
  simp only [cell,kernelSize,contribution,(decode_encodes hg).probeNumber_eq,scalar_eq hg hp hs]

theorem mass_eq (gs : List (List ℕ)) (ws : List ℕ)
    (hp : GoodPlaces d m ps) (hg : ∀ g ∈ gs, GoodMatrix d g)
    (hs : ∀ s ∈ gs.map (substitute d ps), s.length = m ∧ ∀ x ∈ s, x < 2 ^ m) :
    mass d m gs (gs.map (substitute d ps)) ws =
      ((representatives d gs ws).map (fun x => x.2 * contribution x.1)).sum := by
  induction gs generalizing ws with
  | nil => simp [mass,representatives]
  | cons g gs ih =>
    cases ws with
    | nil => simp [mass,representatives]
    | cons w ws =>
      simp only [List.map_cons,List.forall_mem_cons] at hg hs
      have hh := ih ws hg.2 hs.2
      simp only [mass,representatives,List.map_cons,List.zip_cons_cons,List.sum_cons] at hh ⊢
      rw [cell_eq hg.1 hp hs.1,hh]

noncomputable local instance : Fintype (BasisChange 6) := bases 6

theorem sum6 :
    (∑ g : BasisChange 6, contribution g) = 4031741952000 := by
  rw [reps6.sum_eq _ contribution_conj,← mass_eq matrices6 weights6 places_good6 matrices_good6
    (by rw [subst6]; exact sub_bound6),subst6,mass6]

theorem average6 :
    (∑ g : BasisChange 6, contribution g) / frames 6 6 = 200 := by
  rw [sum6]
  decide +kernel

end Gruppen2048.Binary.Fourth.Flat
