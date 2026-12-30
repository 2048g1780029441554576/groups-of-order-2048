module

public import Gruppen2048.CubicFoldSource
public import Gruppen2048.CubicFoldForms
public import Gruppen2048.CubicFoldArrays
public import Gruppen2048.CubicFoldJoined

/-! Eine Rangauswertung mit den freien quadratischen Zeilen als Eingaben.
Die gemeinsame Matrix berücksichtigt sowohl das Tensorgesetz als auch
die Fixpunktgleichung. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d i k : ℕ} {L : Submodule F (Target d)}
    (P : First d) (B : Vec i ≃ₗ[F] L)

noncomputable def constraints := (checkMap P).comp (arrayOf B)

theorem constraints_ker : LinearMap.ker (constraints P B) = valid P B := by
  ext r
  exact checkMap_ker P L (arrayOf B r) (arrayOf_mem B r)

noncomputable def rowAction : Params d i →ₗ[F] Source L →ₗ[F] Coeffs d where
  toFun r :=
    { toFun := fun u => ∑ j : Fin i, sample B u j • r j
      map_add' := by
        intro u v
        simp only [map_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        simp only [map_smul,Pi.smul_apply,RingHom.id_apply,smul_assoc,Finset.smul_sum] }
  map_add' r s := by
    refine LinearMap.ext fun u => ?_
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,Pi.add_apply,
      smul_add,Finset.sum_add_distrib]
  map_smul' c r := by
    refine LinearMap.ext fun u => ?_
    change (∑ j, sample B u j • (c • r j)) = c • ∑ j, sample B u j • r j
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem rowAction_apply (r : Params d i) (u : Source L) :
    rowAction B r u = ∑ j, sample B u j • r j := rfl

theorem rowAction_val (r : Params d i) (u : Module.Dual F (Target d)) (p : Pair d) :
    rowAction B r (L.dualAnnihilator.mkQ u) p = fromField (u (arrayOf B r p)) := by
  rw [rowAction_apply,Finset.sum_apply,arrayOf_apply,sample_value]
  apply toField_inj
  change _ = ∑ j, toField (r j p) * sample B (L.dualAnnihilator.mkQ u) j
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply,map_smul,smul_eq_mul,mul_comm]

theorem rowAction_coord (r : valid P B) :
    rowAction B r.val = (coord P L (solutionMap P L (validMap P B r))).val := by
  refine LinearMap.ext fun u => ?_
  obtain ⟨v,rfl⟩ := L.dualAnnihilator.mkQ_surjective u
  refine funext fun p => ?_
  exact (rowAction_val B r.val v p).trans
    (coord_expand P L (arrayOf B r.val) (solutionMap P L (validMap P B r)).property v p).symm

theorem constraints_space : (LinearMap.ker (constraints P B)).map (rowAction B) = space P L := by
  rw [constraints_ker]
  apply le_antisymm
  · rintro _ ⟨r,hr,rfl⟩
    rw [show rowAction B r = _ from rowAction_coord P B ⟨r,hr⟩]
    exact Subtype.property _
  · intro y hy
    obtain ⟨t,ht⟩ := (coord P L).surjective ⟨y,hy⟩
    obtain ⟨a,rfl⟩ := (solution_bijective P L).2 t
    obtain ⟨r,rfl⟩ := (validMap_bijective P B).2 a
    exact Submodule.mem_map.mpr ⟨r.val,r.property,
      (rowAction_coord P B r).trans (congrArg Subtype.val ht)⟩

theorem constraints_dim :
    Module.finrank F (LinearMap.ker (constraints P B)) = Module.finrank F (space P L) := by
  rw [constraints_ker,valid_rank]
  exact (coord P L).finrank_eq

theorem piece_matrix (K : Submodule F (Target d)) (A : First k) (x : Vec k)
    (a : Vec k →ₗ[F] Source L) :
    piece (changeCoeffs P 1) (Plane.planeRestrictions P K) A x (space P L) a =
    2 ^ ((k+1) * Module.finrank F (Coeffs d) + Module.finrank F (Params d i) -
      Module.finrank F (LinearMap.range (joined (changeCoeffs P 1) (Plane.planeRestrictions P K)
        A x (rowAction B) a (constraints P B)))) :=
  piece_joined _ _ _ _ _ _ _ _ (constraints_space P B) (constraints_dim P B)

theorem family_rank :
    Module.finrank F (family P L) =
      Module.finrank F (Params d i) - Module.finrank F (LinearMap.range (constraints P B)) := by
  have he := LinearMap.finrank_range_add_finrank_ker (constraints P B)
  rw [constraints_ker,valid_rank] at he
  omega

end Gruppen2048.Binary.Third.Pairing.Fold
