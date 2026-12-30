module

public import Gruppen2048.CubicFoldBatch

/-! Die Hilfsrechnung lässt sich auf alle Parameter ausdehnen.
Die linearen Nebenbedingungen werden als zusätzlicher Ausgabeblock
mitgeführt. So ist eine eigene Basis des Kerns nicht erforderlich. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {V U R E : Type} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
    [AddCommGroup R] [Module F R] [AddCommGroup E] [Module F E] {k : ℕ}

abbrev Variables (k : ℕ) (R : Type) (N : Submodule F V) :=
  (Vec k →ₗ[F] V) × R × N

noncomputable def mainMap (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (q : R →ₗ[F] U →ₗ[F] V) (a : Vec k →ₗ[F] U) :
    Variables k R N →ₗ[F] Output k V where
  toFun z := raw f A (0 : Vec 0 →ₗ[F] Vec k) x z.1 + ((q z.2.1).comp a,0,z.2.2.val)
  map_add' p r := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_comp,Submodule.coe_add]
    rw [add_add_add_comm]
    congr 1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact (add_zero (0 : Vec 0 →ₗ[F] V)).symm
  map_smul' c p := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_comp,Submodule.coe_smul,
      RingHom.id_apply,smul_add]
    congr 1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change (0 : Vec 0 →ₗ[F] V) = c • (0 : Vec 0 →ₗ[F] V)
    rw [smul_zero]

noncomputable def sideMap (k : ℕ) (N : Submodule F V) (C : R →ₗ[F] E) :
    Variables k R N →ₗ[F] E where
  toFun z := C z.2.1
  map_add' p r := map_add C _ _
  map_smul' c p := map_smul C _ _

noncomputable def joined (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (q : R →ₗ[F] U →ₗ[F] V) (a : Vec k →ₗ[F] U) (C : R →ₗ[F] E) :=
  (mainMap f N A x q a).prod (sideMap k N C)

theorem side_range (k : ℕ) (N : Submodule F V) (C : R →ₗ[F] E) :
    LinearMap.range (sideMap k N C) = LinearMap.range C := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z.2.1,rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨(0,r,0),rfl⟩

theorem main_range (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (q : R →ₗ[F] U →ₗ[F] V) (a : Vec k →ₗ[F] U) (C : R →ₗ[F] E)
    (T : Submodule F (U →ₗ[F] V)) (h : (LinearMap.ker C).map q = T) :
    (LinearMap.ker (sideMap k N C)).map (mainMap f N A x q a) =
      LinearMap.range (right f N A x T a) := by
  subst T
  ext y
  constructor
  · rintro ⟨⟨X,r,n⟩,hr,rfl⟩
    have hh : r ∈ LinearMap.ker C := hr
    exact ⟨(X,⟨q r,Submodule.mem_map.mpr ⟨r,hh,rfl⟩⟩,n),rfl⟩
  · rintro ⟨⟨X,⟨t,ht⟩,n⟩,rfl⟩
    obtain ⟨r,hr,rfl⟩ := Submodule.mem_map.mp ht
    exact ⟨(X,r,n),hr,rfl⟩

end Gruppen2048.Binary.Third.Pairing.Fold
