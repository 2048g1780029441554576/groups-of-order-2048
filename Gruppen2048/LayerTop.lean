module

public import Gruppen2048.LayerSurj

/-! Die letzte Scherung ist eine gemeinsame Abbildung V → Z für alle
Koordinaten. Der Quotient enthält zusätzlich die k Kopien des mittleren
Zeilenraums. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers Third.Layers.Model

variable {d e h k : ℕ}

def lin (U : V k ≃* V k) : Vec k ≃ₗ[F] Vec k where
  toFun z := (U (Multiplicative.ofAdd z)).toAdd
  invFun z := (U.symm (Multiplicative.ofAdd z)).toAdd
  left_inv z := congrArg Multiplicative.toAdd (U.symm_apply_apply (Multiplicative.ofAdd z))
  right_inv z := congrArg Multiplicative.toAdd (U.apply_symm_apply (Multiplicative.ofAdd z))
  map_add' x y := congrArg Multiplicative.toAdd (map_mul U (Multiplicative.ofAdd x)
    (Multiplicative.ofAdd y))
  map_smul' c x := descend_smul (fun z => (U (Multiplicative.ofAdd z)).toAdd)
    (congrArg Multiplicative.toAdd (map_one U)) c x

variable (s : Family d e) (P : First d) (T : Vec h →ₗ[F] Vec k) (C : ActionData d h k)

def lastMotion (v : (Vec e →ₗ[F] Vec k) × (Vec d →ₗ[F] Vec h)) (x : Vec d) :=
  v.1 (quad s x) + (T (v.2 (P x)) + C (P x) (v.2 (P x)))

theorem last_diag (v : (Vec e →ₗ[F] Vec k) × (Vec d →ₗ[F] Vec h)) :
    diag (columns (lastMotion s P T C v)) = lastMotion s P T C v := by
  have he (x y) : pol (lastMotion s P T C v) x y =
      v.1 (cross s x y + cross s y x) +
        (C (P x) (v.2 (P y)) + C (P y) (v.2 (P x))) := by
    simp only [pol,lastMotion,motion_quad_add,map_add,LinearMap.add_apply]
    abel
  apply reconstruct _ (by simp [lastMotion,quad_zero])
  intro x y z
  rw [he,he,he,cross_split_left,cross_split_right]
  simp only [map_add,LinearMap.add_apply]
  abel

def lastMap : ((Vec e →ₗ[F] Vec k) × (Vec d →ₗ[F] Vec h)) →ₗ[F] (Pair d → Vec k) where
  toFun v := columns (lastMotion s P T C v)
  map_add' u v := by
    apply diag_injective
    funext x
    rw [diag_add,last_diag,last_diag,last_diag]
    simp only [lastMotion,Prod.fst_add,Prod.snd_add,LinearMap.add_apply,map_add]
    abel
  map_smul' c v := by
    rcases scalar_cases c with rfl | rfl
    · simp only [zero_smul,RingHom.id_apply]
      apply diag_injective
      funext x
      rw [last_diag]
      simp [lastMotion,diag_zero]
    · simp

def J : Submodule F (Pair d → Vec k) := LinearMap.range (lastMap s P T C)

theorem mem_J (q : Pair d → Vec k) :
    q ∈ J s P T C ↔ ∃ (l : Vec d →ₗ[F] Vec h) (m : Vec e →ₗ[F] Vec k), ∀ x,
      diag q x + (T (l (P x)) + C (P x) (l (P x))) = m (quad s x) := by
  constructor
  · rintro ⟨⟨m,l⟩,rfl⟩
    refine ⟨l,m,fun x => ?_⟩
    change diag (columns (lastMotion s P T C (m,l))) x + _ = _
    rw [last_diag,lastMotion,add_assoc,twice,add_zero]
  · rintro ⟨l,m,hm⟩
    refine ⟨(m,l),diag_injective (funext fun x => ?_)⟩
    change diag (columns (lastMotion s P T C (m,l))) x = _
    rw [last_diag]
    change m (quad s x) + _ = _
    rw [← hm,add_assoc,twice,add_zero]

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {L : Layers M e h} {K : Layers N e h} {B B' : ActionData d e h}
    {t : Vec d → Vec d → M} {t' : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law B' t'}

def gap (f : Layers.Model u → Layers.Model u → V k)
    (g : Layers.Model v → Layers.Model v → V k) (i : Layers.Model u ≃* Layers.Model v)
    (U : V k ≃* V k) (x y : Layers.Model u) :=
  (U (f x y)).toAdd - (g (i x) (i y)).toAdd

def correction (g : Layers.Model v → Layers.Model v → V k) (i : Layers.Model u ≃* Layers.Model v)
    (l : Vec d →ₗ[F] Vec h) (x : Layers.Model u) :=
  (g (lastElt v (l (i x).val.1)) (i x)).toAdd

variable {f : Layers.Model u → Layers.Model u → V k}
    {g : Layers.Model v → Layers.Model v → V k} {i : Layers.Model u ≃* Layers.Model v}
    {U : V k ≃* V k}

theorem gap_shear (hg : FactorModel.IsNormalizedCocycle g)
    (l : Vec d →ₗ[F] Vec h) (x y : Layers.Model u) :
    adjust (gap f g (i.trans (shear v l)) U) (correction g i l) x y =
      gap f g i U x y + ((bracket g (l (i y).val.1) (i x)).toAdd -
        (g (lastElt v (l (i x).val.1)) (lastElt v (l (i y).val.1))).toAdd) := by
  have he := (of_normalized hg).exchange (lastElt v (l (i x).val.1)) (i x)
    (lastElt v (l (i y).val.1)) (i y) (last_comm v _ _)
  simp only [adjust,gap,correction,MulEquiv.trans_apply,bracket,
    show ∀ a b : V k, (a/b).toAdd = a.toAdd - b.toAdd from fun _ _ => rfl]
  change (U (f x y)).toAdd - (g (lastElt v (l (i x).val.1) * i x)
    (lastElt v (l (i y).val.1) * i y)).toAdd + _ - _ - _ = _
  rw [he,map_mul i,show (i x*i y).val.1 = (i x).val.1 + (i y).val.1 from rfl,map_add,last_add]
  abel

end Gruppen2048.Binary.Fourth.Layer
