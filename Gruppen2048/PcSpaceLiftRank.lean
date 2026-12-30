module

public import Gruppen2048.PcSpaceLiftPack
public import Gruppen2048.PcSpaceJoinOut
public import Gruppen2048.PcSpaceLiftSpan

/-! Die beiden Bitleisten bestimmen die Anzahl der Fixpunkte. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ} {p c t : List ℕ} {π : Vec d →ₗ[F] Vec 3}
    {g : BasisChange d} {b : BasisChange 3}

theorem liftList_range (hp : ProjectionCols π p) (hc : Encodes g c) (ht : Encodes b t) :
    LinearMap.range ((joinOutLinear d).comp (liftSystem π g b)) =
      Submodule.span F {w | w ∈ (liftList d p c t).map (unpack (outSize d))} := by
  rw [column_span]
  congr 1
  ext w
  constructor
  · rintro ⟨j,s,rfl⟩
    exact List.mem_map.mpr ⟨_,(liftList_mem _ _ _ _ _).mpr ⟨j,s,rfl⟩,liftBits_unpack hp hc ht j s⟩
  · intro h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,s,rfl⟩ := (liftList_mem _ _ _ _ _).mp ha
    exact ⟨j,s,(liftBits_unpack hp hc ht j s).symm⟩

theorem liftList_rank (hp : ProjectionCols π p) (hc : Encodes g c) (ht : Encodes b t) :
    Module.finrank F (LinearMap.range (liftSystem π g b)) = bitRank (liftList d p c t) := by
  rw [joinOut_rank, liftList_range hp hc ht, bitRank_eq _ _ (liftList_lt hp hc t)]

theorem liftGoal_rank (hp : ProjectionCols π p) (hc : Encodes g c) (ht : Encodes b t) :
    Module.finrank F (LinearMap.range (liftEnlarged (liftSystem π g b) (unit,0))) =
      bitRank (liftGoal d :: liftList d p c t) := by
  have hb : ∀ a ∈ liftGoal d :: liftList d p c t, a < 2 ^ outSize d :=
    List.forall_mem_cons.mpr ⟨liftGoal_lt d, liftList_lt hp hc t⟩
  rw [joinOut_rank, enlarged_postcomp, enlarged_range, liftList_range hp hc ht,
    bitRank_eq _ _ hb, List.map_cons, liftGoal_unpack, joinOutLinear_apply, sup_comm]
  have he (v : Vec (outSize d)) (vs : List (Vec (outSize d))) :
      {w | w ∈ v :: vs} = insert v {w | w ∈ vs} := by ext w; exact List.mem_cons
  rw [he,Submodule.span_insert]

theorem liftNumber_eq (hp : ProjectionCols π p) (hc : Encodes g c) (ht : Encodes b t) :
    liftTerm π g b = liftNumber d p c t := by
  have hl : Module.finrank F (Fin 3 → Vec d) = 3*d := by
    rw [Module.finrank_pi_fintype]
    simp [Vec, Module.finrank_pi]
  rw [liftTerm_system,lift_add_column_rank,hl,liftGoal_rank hp hc ht,liftList_rank hp hc ht]
  rfl

end Gruppen2048.Binary.Space
