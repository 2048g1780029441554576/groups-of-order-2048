module

public import Gruppen2048.CubicRawRank
public import Gruppen2048.CubicImageDiff

/-! Die Summe über lineare Abbildungen t kann mit der Summe über
die Hilfsabbildungen a vertauscht werden. Das Produkt t ∘ a ist bei
festem a linear in t und bei festem t linear in a. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {V U : Type} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
    {k : ℕ}

abbrev Output (k : ℕ) (V : Type) [AddCommGroup V] [Module F V] :=
  (Vec k →ₗ[F] V) × (Vec 0 →ₗ[F] V) × V

noncomputable def left (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (t : U →ₗ[F] V) :
    ((Vec k →ₗ[F] V) × (Vec k →ₗ[F] U) × N) →ₗ[F] Output k V where
  toFun z := raw f A (0 : Vec 0 →ₗ[F] Vec k) x z.1 + (t.comp z.2.1,0,z.2.2.val)
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.comp_add,Submodule.coe_add]
    rw [add_add_add_comm]
    congr 1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact (add_zero (0 : Vec 0 →ₗ[F] V)).symm
  map_smul' c p := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.comp_smul,Submodule.coe_smul,
      RingHom.id_apply,smul_add]
    congr 1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change (0 : Vec 0 →ₗ[F] V) = c • (0 : Vec 0 →ₗ[F] V)
    rw [smul_zero]

noncomputable def right (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (T : Submodule F (U →ₗ[F] V)) (a : Vec k →ₗ[F] U) :
    ((Vec k →ₗ[F] V) × T × N) →ₗ[F] Output k V where
  toFun z := raw f A (0 : Vec 0 →ₗ[F] Vec k) x z.1 + (z.2.1.val.comp a,0,z.2.2.val)
  map_add' p q := by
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

theorem switch (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (T : Submodule F (U →ₗ[F] V)) (t : T) (X : Vec k →ₗ[F] V)
    (a : Vec k →ₗ[F] U) (n : N) :
    left f N A x t.val (X,a,n) = right f N A x T a (X,t,n) := rfl

end Gruppen2048.Binary.Third.Pairing.Fold
