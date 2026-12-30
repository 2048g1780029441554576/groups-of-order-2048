module

public import Gruppen2048.QuarticFlatJointAxisChoice
public import Gruppen2048.QuarticFlatJointWordBasis

/-! The unique subspace of linear factors belonging to a stable product space. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

open Third.Pairing

variable {i : Fin d} {z : ℕ} {gs as : List ℕ}

variable {m : ℕ} {ps : Places} {f f' : Flags g r} {js js' : List ℕ}
    {J J' : Submodule F (Covec d)}

abbrev factorSpace (f : Flags g r) := f.val.2.val.comap (pureLinear f.val.1)

theorem factors_image (f : Flags g r) :
    (factorSpace f).map (pureLinear f.val.1) = f.val.2.val :=
  Submodule.map_comap_eq_self f.property.2.2.1

theorem factors_rank (f : Flags g r) : Module.finrank F (factorSpace f) = r := by
  rw [(Submodule.equivMapOfInjective _ (prod_inj f.property.1) (factorSpace f)).finrank_eq,
    factors_image,f.val.2.property]

theorem pull_char (hc : ∀ x, C' (P x) = C x) : pullForm P C = C' := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := P.surjective x
  change C (P.symm (P x)) = _
  rw [P.symm_apply_apply,hc]

theorem advance_product (P : BasisChange d) (C l : Covec d) :
    advance P (pureLinear C l) = pureLinear (pullForm P C) (pullForm P l) :=
  change_productCol P 1 C l

theorem factors_stable (f : Flags g r) : ∀ l ∈ factorSpace f, pullForm g l ∈ factorSpace f := by
  intro l hl
  have he : advance g (pureLinear f.val.1 l) ∈ f.val.2.val := f.property.2.2.2 _ hl
  rw [advance_product,pull_char f.property.2.1] at he
  exact he

theorem factors_move (hc : ∀ x, f'.val.1 (P x) = f.val.1 x)
    (hj : (factorSpace f).map (Code.pulled P).toLinearMap = factorSpace f') :
    ∀ q, advance P q ∈ f'.val.2.val ↔ q ∈ f.val.2.val := by
  intro q
  rw [← factors_image f,← factors_image f',← hj]
  constructor
  · rintro ⟨_,⟨l,hl,rfl⟩,he⟩
    refine ⟨l,hl,(advance P).injective ?_⟩
    rw [advance_product,pull_char hc]
    exact he
  rintro ⟨l,hl,rfl⟩
  refine ⟨_,⟨l,hl,rfl⟩,?_⟩
  rw [advance_product,pull_char hc]
  rfl

theorem product_span (hp : GoodPlaces d m ps) (C : Covec d) (hj : Span (Code.coordinates d) J js) :
    Span (coeffCodec hp) (J.map (pureLinear C)) (js.map (productWord ps (covecCode C))) := by
  constructor
  · intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact productWord_bound hp _ _
  rw [← hj.eq,Submodule.map_span]
  apply congrArg (Submodule.span F)
  ext q
  constructor
  · rintro ⟨y,hy,hq⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    let l := (Code.coordinates d).symm (unpack d x)
    have hl : covecCode l = x := covecCode_ofVec (hj.bound _ hx)
    refine ⟨l,⟨x,hx,(Code.coordinates d).apply_symm_apply _⟩,(coeffCodec hp).injective ?_⟩
    rw [hq,← hl,productWord_eq hp]
    rfl
  rintro ⟨l,⟨x,hx,he⟩,rfl⟩
  have hl : covecCode l = x := unpack_inj (covec_bound _) (hj.bound _ hx)
    ((funext (covec_unpack l)).trans he)
  refine ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
  rw [← hl,productWord_eq hp]
  rfl

end Gruppen2048.Binary.Fourth.Flat.Joint
