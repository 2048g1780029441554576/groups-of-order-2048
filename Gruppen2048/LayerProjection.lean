module

public import Gruppen2048.LayerPeriods
public import Gruppen2048.LayerFubini

/-! Die gemeinsame Projektion darf zuerst die konstanten Scherungen J
und das Bild der linearen Differenz beseitigen. Es verbleibt das Bild
der übrigen Perioden. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

section Projection

variable {W Y T : Type} [AddCommGroup W] [Module F W] [Module.Finite F W]
    [AddCommGroup Y] [Module F Y] [Module.Finite F Y] [AddCommGroup T] [Module F T]

theorem projected_dimension (π : W →ₗ[F] Y) (hp : Function.Surjective π) (R : Submodule F Y) :
    Module.finrank F W - Module.finrank F ↥(R.comap π) =
      Module.finrank F Y - Module.finrank F R := by
  let f := R.mkQ.comp π
  have hr := LinearMap.range_eq_top.mpr (show Function.Surjective f from
    R.mkQ_surjective.comp hp)
  have hk : LinearMap.ker f = R.comap π := by
    change (LinearMap.ker R.mkQ).comap π = _
    rw [Submodule.ker_mkQ]
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hr,finrank_top,hk] at h
  have hq := Submodule.finrank_quotient_add_finrank R
  omega

theorem projected_count (N K D : Submodule F W) (π : W →ₗ[F] Y) (R : T →ₗ[F] Y)
    (hp : Function.Surjective π) (hk : LinearMap.ker π = K ⊔ D) (hle : K ≤ N)
    (hr : LinearMap.range R = N.map π) (b : W) [Decidable (b ∈ N ⊔ D)] :
    (if b ∈ N ⊔ D then 2^(Module.finrank F W - Module.finrank F ↥(N ⊔ D)) else 0) =
      solutions (Module.finrank F Y) R (π b) := by
  have he : (LinearMap.range R).comap π = N ⊔ D := by
    rw [hr,Submodule.comap_map_eq,hk,← sup_assoc,sup_eq_left.mpr hle]
  have hb : π b ∈ LinearMap.range R ↔ b ∈ N ⊔ D := by
    rw [← he,Submodule.mem_comap]
  have hd := projected_dimension π hp (LinearMap.range R)
  rw [he] at hd
  unfold solutions
  split
  next h => rw [ite_eq_left (hb.mpr h),hd]
  next h => rw [ite_eq_right (mt hb.mp h)]

end Projection

namespace Start

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r) (P : Sym r)

theorem fixed_covered {I : Type} [Fintype I] (v : I → Lower r)
    (hi : Function.Injective (fun i => o.indexOf (v i)))
    (hs : ∀ z : Points r, P • z = z → ∃ i, z ∈ o.cell (v i)) :
    Nat.card (MulAction.fixedBy (Points r) P) = ∑ i, o.pointsFixed (v i) P := by
  let X := ↥(MulAction.fixedBy (Points r) P)
  choose f hf using fun z : X => hs z.val z.property
  have he (z : X) (i : I) : f z = i ↔ z.val ∈ o.cell (v i) := by
    rw [← projectCell_eq, (o.projectCell_eq _ _).mpr (hf z)]
    exact hi.eq_iff.symm
  rw [card_total_fibers f]
  refine Finset.sum_congr rfl fun i _ => Nat.card_congr ?_
  exact {
    toFun := fun z => ⟨z.val.val,(he z.val i).mp z.property,z.val.property⟩
    invFun := fun z => ⟨⟨z.val,z.property.2⟩,(he _ i).mpr z.property.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem fixed_projected {I T Y : Type} [Fintype I] [AddCommGroup T] [Module F T]
    [AddCommGroup Y] [Module F Y] [Module.Finite F Y]
    {U : V k ≃* V k} (ht : OnTop (⟨A,r⟩ : Frame d e h k) P.val U)
    (v : I → Lower r) (b : I → Pair d → Vec k)
    (π : (Pair d → Vec k) →ₗ[F] Y) (R : I → T →ₗ[F] Y)
    (hi : Function.Injective (fun i => o.indexOf (v i)))
    (hs : ∀ z : Points r, P • z = z → ∃ i, z ∈ o.cell (v i))
    (hb : ∀ i, P • o.classOf (v i,0) = o.classOf (v i,b i))
    (hp : Function.Surjective π)
    (hk : LinearMap.ker π = J A.s 1 r.T r.C ⊔ LinearMap.range (deltaTop P.val U))
    (hr : ∀ i, LinearMap.range (R i) = (o.periods (v i)).map π) :
    Nat.card (MulAction.fixedBy (Points r) P) =
      ∑ i, solutions (Module.finrank F Y) (R i) (π (b i)) := by
  classical
  rw [o.fixed_covered P v hi hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [o.fixed_rank (v i) P ht (b i) (hb i)]
  exact projected_count _ _ _ π _ hp hk (o.J_le_periods _) (hr i) _

#print axioms fixed_projected

end Start
end Gruppen2048.Binary.Fourth.Layer
