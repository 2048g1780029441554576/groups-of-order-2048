module

public import Gruppen2048.CubicRestricted
public import Gruppen2048.CubicOrigin
public import Gruppen2048.CubicNativeRelations

/-! Bei eindimensionaler letzter Schicht besitzt die affine Wirkung
einen gemeinsamen Fixpunkt. Das Lösbarkeitshindernis entfällt hier
für jedes Element des Stabilisators. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

open Layers Layers.Model

variable {d e h : ℕ}

namespace Layers.Model

variable {M : Type} [AddCommGroup M] {L : Layers M e h} {B : ActionData d e h}
    {t r : Vec d → Vec d → M} {u : L.Law B t} {v : L.Law B r}
    {s : Family d e} {P : Vec d ≃ₗ[F] Vec d} {Q : Vec e ≃ₗ[F] Vec e}
    {Z : Vec h ≃ₗ[F] Vec h} {f : M ≃+ M} {l : Vec d → Vec e} {k : M → Vec h}

theorem Witness.image_normalized (a : Witness u v s s P Q Z f l)
    (hu : Over u s) (hv : Over v s) (hk : L.Splits k) (hn : Normalized v k) :
    ∃ U : Vec e →ₗ[F] Vec h,
      (∀ x, B x = L.square → k (t x x) + U (quad s x) = 0) ∧
      (∀ x y, B x = 0 → B y = 0 →
        k (skew t x y) + U (cross s x y + cross s y x) = 0) := by
  obtain ⟨U,hU⟩ := hk.difference f Z a.inc_eq
  have he (m : M) (hm : m+m=0) (hz : k (f m) = 0) :
      k m + Z.symm (U (L.proj m)) = 0 := by
    apply Z.injective
    rw [map_add,Z.apply_symm_apply,← hU m hm,hz,map_zero]
  refine ⟨Z.symm.toLinearMap.comp U,?_,?_⟩
  · intro x hx
    have hh := he (t x x) (square_two u x hx)
      ((congrArg k (a.square_on_affine x hx)).trans (hn.1 _ (a.on_affine x hx)))
    rw [hu] at hh
    exact hh
  · intro x y hx hy
    have hh := he (skew t x y) (skew_two u x y hx hy)
      ((congrArg k (a.skew_on_zero hu hv x y hx hy)).trans
        (hn.2 _ _ (a.on_zero x hx) (a.on_zero y hy)))
    have hp : L.proj (skew t x y) = cross s x y + cross s y x := by
      rw [skew,map_sub,hu,hu,sub_eq_add_neg,neg_eq_of_add_eq_zero_left (twice _)]
    rw [hp] at hh
    exact hh

end Layers.Model

namespace Datum

variable (A : Datum d e 1)

private theorem pair_cancel (x y z : Vec 1) (ha : x+y=0) (hb : x+z=0) : y = z :=
  add_left_cancel (ha.trans hb.symm)

theorem normalized_unique {k : Carrier A.S → Vec 1} (hk : A.kernel.Splits k)
    {a b : Pair d → Vec 1} (hn : Normalized (A.law b) k)
    {g : Changes3 d e 1} (p : A.Sends A g a b) : A.point a = A.point b := by
  obtain ⟨_,_,m⟩ := p
  obtain ⟨U,hd,hc⟩ := m.image_normalized (A.over a) (A.over b) hk hn
  apply (A.restricted_eq a b).mpr
  refine ⟨U,?_,?_⟩
  · intro x hx
    have h1 := hd x hx
    have h2 := hn.1 x hx
    have hi := square_two A.base x hx
    rw [shifted_diag,hk.add_inc _ _ hi,add_assoc] at h1
    rw [shifted_diag,hk.add_inc _ _ hi] at h2
    exact pair_cancel _ _ _ h1 h2
  · intro x y hx hy
    have h1 := hc x y hx hy
    have h2 := hn.2 x y hx hy
    have hi := skew_two A.base x y hx hy
    rw [shift_skew,hk.add_inc _ _ hi,add_assoc] at h1
    rw [shift_skew,hk.add_inc _ _ hi] at h2
    exact pair_cancel _ _ _ h1 h2

theorem common_fixed : ∃ x : A.space, ∀ g : A.stabilizer, g • x = x := by
  obtain ⟨k,hk⟩ := A.kernel.splits_exists
  obtain ⟨b,hb⟩ := normalizing_param A.base hk
  refine ⟨A.point b,?_⟩
  intro g
  obtain ⟨a,ha⟩ := Admits.sends (show A.Admits A g.val from g.property) b
  rw [(A.smul_iff g b a).mpr ha]
  exact A.normalized_unique hk hb ha.symm

theorem fixed_pow_one (g : A.stabilizer) :
    Nat.card (MulAction.fixedBy A.space g) =
      2 ^ Module.finrank F (LinearMap.ker (A.equation g)) := by
  obtain ⟨x,hx⟩ := A.common_fixed
  rw [A.fixed_card,ite_eq_left ((A.fixed_iff g).mp ⟨x,hx g⟩)]
  exact A.linear_fixed_card g

end Datum

end Gruppen2048.Binary.Third
