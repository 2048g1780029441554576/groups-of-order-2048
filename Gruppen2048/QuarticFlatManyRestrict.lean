module

public import Gruppen2048.QuarticFlatIncList
public import Gruppen2048.CubicOrigin
public import Gruppen2048.CubicCompatible
public import Gruppen2048.CubicAbelian

/-! Restrict the cubic obstruction before lifting. The restricted quadratic map need not span the middle space. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many

open Third Third.Pairing

variable {d e : ℕ} {a : Base d e} {j : a.Q → a.Q → F}

def Action (n : Vec d →ₗ[F] Covec e) : ActionData d e 1 where
  toFun x := fromField.comp (n x)
  map_add' x y := by ext w; simp
  map_smul' t x := by apply LinearMap.ext; intro w; simp only [map_smul,LinearMap.comp_apply,LinearMap.smul_apply,RingHom.id_apply]

def Fits (a : Base d e) (s : Covec e) (n : Vec d →ₗ[F] Covec e) :=
  ∀ x y, a.C x = 0 → a.C y = 0 →
    let w := cross a.S x y + cross a.S y x
    n y (quad a.S x) = n x w + s w

abbrev scalar (s : Covec e) := fromField.comp s

theorem fits_iff (a : Base d e) (s : Covec e) (n : Vec d →ₗ[F] Covec e) :
    Fits a s n ↔ ∀ x y, a.C x = 0 → a.C y = 0 →
      Third.obstruction (defect a.S (scalar s) (Action n)) x y = 0 := by
  have he (x y : Vec d) :
      Third.obstruction (defect a.S (scalar s) (Action n)) x y = 0 ↔
      n y (quad a.S x) = n x (cross a.S x y + cross a.S y x) + s (cross a.S x y + cross a.S y x) := by
    rw [defect_obstruction,← toField_inj.eq_iff,map_add toField,map_add toField,map_zero]
    change s _ + (n x _ + n y _) = 0 ↔ _
    rw [← add_assoc,add_comm (s _),add_comm _ (n y _),← deltaWords_sub_eq_add,sub_eq_zero]
  simp only [he,Fits]

theorem restricted_lift {M : Type} [AddCommGroup M] (L : Layers M e 1)
    (B : ActionData d e 1) (p : Vec d →ₗ[F] Vec d)
    (h : ∀ x y, Third.obstruction (defect a.S L.square B) (p x) (p y) = 0) :
    ∃ t, L.Law (B.comp p) t ∧ ∀ x y, L.proj (t x y) = cross a.S (p x) (p y) := by
  let f : Third.Cubic d 1 := fun x y z => defect a.S L.square B (p x) (p y) (p z)
  have ht := defect_tri a.S L.square B
  have hf : IsTri f := by
    constructor
    · intro x y z w; unfold f; rw [map_add,ht.left]
    · intro x y z w; unfold f; rw [map_add,ht.mid]
    · intro x y z w; unfold f; rw [map_add,ht.right]
  obtain ⟨c,hc,hl,hr⟩ := normalized_boundary hf ((boundary_iff_obstruction hf).mpr h)
  obtain ⟨v,hv⟩ := L.above_exists a.S
  let t (x y) := sectionLift v (p x) (p y) + L.inc (c x y)
  have hq (x y) : L.proj (t x y) = cross a.S (p x) (p y) := by
    unfold t; rw [map_add,hv.proj_lift,L.proj_inc,add_zero]
  refine ⟨t,⟨?_,?_,?_⟩,hq⟩
  · intro x y z
    rw [hq]
    have he := congrFun (congrFun (congrFun hc x) y) z
    have hu := hv.lift_boundary (p x) (p y) (p z)
    have hg : L.inc (delta c x y z) =
        L.inc (beta a.S L.square (p x) (p y) (p z)) +
        L.inc (B (p x) (cross a.S (p y) (p z))) := by
      rw [he]; exact map_add L.inc _ _
    simp only [delta,map_add] at hg
    dsimp only [t,LinearMap.comp_apply]
    rw [map_add p,map_add p]
    have hx := L.inc_twice (beta a.S L.square (p x) (p y) (p z))
    have hsum := congrArg₂ (· + ·) hu hg
    rw [← add_assoc (L.inc (beta a.S L.square (p x) (p y) (p z))),hx,zero_add] at hsum
    refine Eq.trans ?_ hsum
    simp only [sub_eq_add_neg,neg_add,L.neg_inc]
    abel
  · intro x; simp [t,sectionLift,hl,bitLift_zero]
  · intro x; simp [t,sectionLift,hr,bitLift_zero]

end Gruppen2048.Binary.Fourth.Flat.Base.Many
