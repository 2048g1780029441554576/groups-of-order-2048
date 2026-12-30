module

public import Gruppen2048.CubicPlaneRank
public import Gruppen2048.CubicPlaneMixedEq
public import Gruppen2048.CubicPlanePureEq
public import Gruppen2048.CubicPlaneRows
public import Gruppen2048.CubicPlaneCycle
public import Gruppen2048.CubicLineSum

/-! Geordnete Beschreibungen der Fixpunkte mit zweidimensionalem Träger. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

open Intrinsic

variable {d : ℕ} {P : First d}

abbrev High (P : First d) :=
  {u : TensorKey P 2 // Module.finrank F (tensorRows u.t) ≠ 1}

abbrev Line (d : ℕ) := LineKey (1 : First d)

structure Pure (P : First d) where
  l : Covec d
  g : Covec d
  b : Covec d
  hl : l ≠ 0
  hg : g ≠ 0
  ne : l ≠ g
  hb : b ≠ 0
  fixed : tensorMove P (pureTensor l g b) = pureTensor l g b

structure Mixed (P : First d) where
  u : Line d
  v : Line d
  ne : u.l ≠ v.l
  fixed : tensorMove P (mixedTensor u.l v.l u.b v.b) = mixedTensor u.l v.l u.b v.b

theorem Pure.ext {a b : Pure P} (hl : a.l = b.l) (hg : a.g = b.g) (hb : a.b = b.b) :
    a = b := by
  cases a; cases b
  simp only at hl hg hb
  subst_vars
  rfl

theorem Mixed.ext {a b : Mixed P} (hu : a.u = b.u) (hv : a.v = b.v) :
    a = b := by
  cases a; cases b
  simp only at hu hv
  subst_vars
  rfl

instance pure_finite (P : First d) : Finite (Pure P) := by
  have : Finite (Covec d) :=
    Finite.of_injective (fun m : Covec d => (m : Vec d → F)) DFunLike.coe_injective
  refine Finite.of_injective (fun a : Pure P => (a.l,a.g,a.b)) ?_
  intro a b h
  obtain ⟨hl,hh⟩ := Prod.mk.inj h
  exact Pure.ext hl (Prod.mk.inj hh).1 (Prod.mk.inj hh).2

instance mixed_finite (P : First d) : Finite (Mixed P) := by
  refine Finite.of_injective (fun a : Mixed P => (a.u,a.v)) ?_
  intro a b h
  exact Mixed.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

def toHigh (t : TensorFn d) (ht : tensorMove P t = t) (hq : tensorIn t ⊤)
    (hl : tensorLaw t) (hr : Module.finrank F (tensorRows t) = 2) : High P :=
  ⟨⟨t,ht,hq,hl,by
     intro h
     rw [tensor_rows_finrank _ hq,h,finrank_bot] at hr
     contradiction, hr.le⟩,by rw [hr]; decide⟩

def Pure.key (a : Pure P) : High P :=
  toHigh _ a.fixed (pureTensor_inside _ _ _) (pureTensor_law _ _ _)
    (pureTensor_rank _ _ _ a.hl a.hg a.ne a.hb)

def Mixed.key (a : Mixed P) : High P :=
  toHigh _ a.fixed (mixedTensor_inside _ _ _ _) (mixedTensor_law _ _ _ _)
    (mixedTensor_rank _ _ _ _ a.ne a.u.nz a.u.ne a.v.nz a.v.ne)

theorem high_ext {x y : High P} (h : x.val.t = y.val.t) : x = y := by
  rcases x with ⟨⟨_,_,_,_,_,_⟩,_⟩
  rcases y with ⟨⟨_,_,_,_,_,_⟩,_⟩
  simp only at h
  subst_vars
  rfl

theorem high_rank (x : High P) : Module.finrank F (tensorRows x.val.t) = 2 := by
  have h := x.val.small
  have hn := x.property
  have hg := x.val.gap_lt
  unfold TensorKey.gap at hg
  omega

theorem Pure.key_eq (a b : Pure P) : a.key = b.key ↔
    b.l ∈ Submodule.span F ({a.l,a.g} : Set (Covec d)) ∧
    b.g ∈ Submodule.span F ({a.l,a.g} : Set (Covec d)) ∧ b.b = a.b := by
  rw [← pureTensor_eq a.l a.g a.b b.l b.g b.b a.hl a.hg a.ne a.hb b.hl b.hg b.ne b.hb]
  exact ⟨fun h => congrArg (fun x : High P => x.val.t) h,fun h => high_ext h⟩

theorem Mixed.key_eq (a b : Mixed P) : a.key = b.key ↔
    (a.u = b.u ∧ a.v = b.v) ∨ (a.u = b.v ∧ a.v = b.u) := by
  have he : a.key = b.key ↔ mixedTensor a.u.l a.v.l a.u.b a.v.b =
      mixedTensor b.u.l b.v.l b.u.b b.v.b :=
    ⟨fun h => congrArg (fun x : High P => x.val.t) h,fun h => high_ext h⟩
  have hi (x y : Line d) : lineTensor x.l x.b = lineTensor y.l y.b ↔ x = y :=
    LineKey.tensor_inj.eq_iff
  rw [he,mixedTensor_eq _ _ _ _ _ _ _ _ a.ne a.u.nz a.u.ne a.v.nz a.v.ne b.ne
    b.u.nz b.u.ne b.v.nz b.v.ne,hi,hi,hi,hi]

end Gruppen2048.Binary.Third.Plane
