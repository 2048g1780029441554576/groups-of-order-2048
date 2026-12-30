module

public import Gruppen2048.LayerMixedTest

/-! Interpretation des gemeinsamen mittleren Schersystems. Bei festem
Elterntransport ist die verbleibende freie Variable eine einzige
lineare Abbildung Z → U. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third Third.Layers

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}
    (o : Start r) (x y : Lower r)

abbrev GroupAt := Layers.Model (A.law (o.g+x.val.1))

def Liftable (i : o.GroupAt x ≃* o.GroupAt y) : Prop :=
  ∃ p : Pair d → Vec k, Exact (fun u v =>
    o.cocycle (x,0) u v - o.cocycle (y,0) (i u) (i v) - bil p u.val.1 v.val.1)

theorem liftable_iff {a : Vec d →ₗ[F] Vec e} {b : Vec e →ₗ[F] Vec h}
    {i : o.GroupAt x ≃* o.GroupAt y} {w : Twist A.s → Vec h}
    (hi : Above (parent A (o.g+x.val.1)) (parent A (o.g+y.val.1)) i (midMove A.s a) w)
    (hw : ∀ v, w (firstFactor A.s v) = b v) :
    o.Liftable x y i ↔ ∃ z : Vec h →ₗ[F] Vec k,
      x.val.2.1 = y.val.2.1 + (r.T.comp b + z.comp A.S) ∧
      x.val.2.2 = y.val.2.2 + shearAction r (a,b,z) := by
  obtain ⟨c,l,hc,hl⟩ := hi.gap_pull (o.cap_law x) (o.cap_law y) (fun _ => rfl)
  have hn := hi.residue_central (o.cap_law x) (o.cap_law y) (fun _ => rfl) (fun _ _ => rfl) hc
  have he : o.Liftable x y i ↔ ∃ p : Pair d → Vec k, Exact (fun u v =>
      c ((parent A (o.g+x.val.1)).π u) ((parent A (o.g+x.val.1)).π v) -
        bil p u.val.1 v.val.1) := by
    unfold Liftable
    rw [o.cap_eq,o.cap_eq]
    exact exists_congr fun p => adjust_shift (b := l)
      (c := fun u v => _ - _) hl (fun u v => bil p u.val.1 v.val.1)
  rw [he,mixed_test _ hn]
  refine exists_congr fun z => ?_
  simp only [o.read_sq x y a b hw hc hi.zero,o.read_skew x y a b hw hc]
  constructor
  · rintro ⟨hS,hB⟩
    constructor
    · apply LinearMap.ext
      intro v
      have hh := hS v
      rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add] at hh
      simp only [LinearMap.add_apply,LinearMap.comp_apply,hh]
      abel
    · apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro v
      have hh := hB (0,u) v
      dsimp only at hh
      rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add,sub_eq_iff_eq_add] at hh
      simp only [LinearMap.add_apply,hh,action_eval]
      abel
  · rintro ⟨hS,hB⟩
    constructor
    · intro v
      rw [hS]
      simp only [LinearMap.add_apply,LinearMap.comp_apply]
      abel
    · intro u v
      rw [hB]
      simp only [LinearMap.add_apply,action_eval]
      abel

theorem liftable_matrix {a : Vec d →ₗ[F] Vec e} {b : Vec e →ₗ[F] Vec h}
    {i : o.GroupAt x ≃* o.GroupAt y} {w : Twist A.s → Vec h}
    (hi : Above (parent A (o.g+x.val.1)) (parent A (o.g+y.val.1)) i (midMove A.s a) w)
    (hw : ∀ v, w (firstFactor A.s v) = b v)
    (hg : x.val.1 = y.val.1 + motionMap A.s A.S A.B (b,a)) :
    o.Liftable x y i ↔ ∃ z : Vec h →ₗ[F] Vec k, x = moveLower y (a,b,z) := by
  rw [o.liftable_iff x y hi hw]
  refine exists_congr fun z => ?_
  rw [Subtype.ext_iff,Prod.ext_iff,Prod.ext_iff]
  exact ⟨fun h => ⟨hg,h⟩,fun h => h.2⟩

#print axioms liftable_matrix

end Gruppen2048.Binary.Fourth.Layer.Start
