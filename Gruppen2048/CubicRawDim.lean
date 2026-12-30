module

public import Gruppen2048.CubicFilter

/-! Eine Urbilddimension lässt sich durch den Rang einer einzigen
Matrix im Ausgangsraum bestimmen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

def factorProd (S : Submodule F V) (T : Submodule F W) : S.prod T ≃ₗ[F] S × T where
  toFun x := (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
  invFun x := ⟨(x.1.val,x.2.val),x.1.property,x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem range_sup_quot (f : V →ₗ[F] W) (N : Submodule F W) :
    (N ⊔ LinearMap.range f).map N.mkQ = LinearMap.range (N.mkQ.comp f) := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨z,hz,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hu
    exact ⟨v,by rw [map_add,(Interval.mkQ_eq_zero _ _).mpr hz,zero_add]; rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨f v,(show LinearMap.range f ≤ N ⊔ LinearMap.range f from le_sup_right) (LinearMap.mem_range_self f v),rfl⟩

variable [Module.Finite F V] [Module.Finite F W]

theorem prod_dim (S : Submodule F V) (T : Submodule F W) :
    Module.finrank F (S.prod T) = Module.finrank F S + Module.finrank F T :=
  (factorProd S T).finrank_eq.trans Module.finrank_prod

theorem comap_dim (f : V →ₗ[F] W) (N : Submodule F W) :
    Module.finrank F (N.comap f) + Module.finrank F ↥(N ⊔ LinearMap.range f : Submodule F W) =
      Module.finrank F V + Module.finrank F N := by
  have he : N.comap f = LinearMap.ker (N.mkQ.comp f) :=
    Submodule.ext fun x => (Interval.mkQ_eq_zero N (f x)).symm
  have hr := Interval.finrank_map_add N (N ⊔ LinearMap.range f) le_sup_left
  rw [range_sup_quot] at hr
  rw [he,← hr,← add_assoc,add_comm (Module.finrank F (LinearMap.ker _)),
    LinearMap.finrank_range_add_finrank_ker]

end Gruppen2048.Binary.Third.Pairing
