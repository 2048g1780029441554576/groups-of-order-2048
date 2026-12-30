module

public import Gruppen2048.LayerSwitchMark
public import Gruppen2048.CubicWideRange

/-! Marken und ihre Erweiterungsräume. Der Elternwechsel wirkt durch
Rückzug. Zusammen mit der Ebene bestimmt die Marke den ganzen Rahmen
bis auf einen Basiswechsel der dritten Schicht. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Switch

open Third Third.Wide
variable {d e h : ℕ} {s t : Family d e}

theorem top_id (u : V 1 ≃* V 1) (x : Vec 1) :
    u (Multiplicative.ofAdd x) = Multiplicative.ofAdd x := by
  have two : ∀ a b : Vec 1, a = 0 ∨ b = 0 ∨ a = b := by decide +kernel
  rcases two (u (Multiplicative.ofAdd x)).toAdd x with ha | hb | hab
  · have hh : u (Multiplicative.ofAdd x) = 1 := congrArg Multiplicative.ofAdd ha
    exact hh.trans (u.injective (hh.trans (map_one u).symm)).symm
  · subst x
    exact map_one u
  · exact congrArg Multiplicative.ofAdd hab

namespace Tensor

variable (P : First d) (Q : First e) (hq : ∀ x, Q (quad s x) = quad t (P x))

def pull (hq : ∀ x, Q (quad s x) = quad t (P x)) (m : Tensor t) : Tensor s :=
  ⟨solveMove P Q hq m.t,(solveMove P Q hq).toLinearMap.comp (m.c.comp P.toLinearMap)⟩

variable {P Q} {A D : Datum d e h} {Z : First h}

theorem shift (p : A.Admits D (P,Q,Z)) (f : Vec h →ₗ[F] Vec 1) :
    solveMove P Q p.quad_eq (row D f) = row A (f.comp Z.toLinearMap) := by
  refine Subtype.ext (Prod.ext (LinearMap.ext fun w => ?_)
    (LinearMap.ext fun x => LinearMap.ext fun w => ?_))
  · change (row D f).val.1 (Q w) = _
    rw [row_S,row_S,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
    exact congrArg f (p.square_eq w).symm
  · change (row D f).val.2 (P x) (Q w) = _
    rw [row_B,row_B,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
    exact congrArg f (p.action_eq x w).symm

theorem range_shift (p : A.Admits D (P,Q,Z)) :
    (LinearMap.range (row D)).map (solveMove P Q p.quad_eq).toLinearMap =
      LinearMap.range (row A) := by
  apply le_antisymm
  · rintro _ ⟨_,⟨f,rfl⟩,rfl⟩
    exact ⟨_,(shift p f).symm⟩
  · rintro _ ⟨f,rfl⟩
    refine ⟨_,⟨f.comp Z.symm.toLinearMap,rfl⟩,?_⟩
    rw [LinearEquiv.coe_toLinearMap,shift p]
    congr 1
    ext z
    simp

theorem pull_iff (p : A.Admits D (P,Q,Z)) (r : Next A 1) (v : Next D 1) :
    pull P Q p.quad_eq (ofNext D v) = ofNext A r ↔
      (∀ z, r.T z = v.T (Z z)) ∧ ∀ x z, r.C x z = v.C (P x) (Z z) := by
  constructor
  · intro he
    have ht : solveMove P Q p.quad_eq (row D v.T) = row A r.T := congrArg Tensor.t he
    have hc (x) : solveMove P Q p.quad_eq (row D (v.C (P x))) = row A (r.C x) :=
      LinearMap.congr_fun (congrArg Tensor.c he) x
    rw [shift p] at ht
    refine ⟨LinearMap.congr_fun ((row_injective A) ht.symm),fun x => ?_⟩
    exact LinearMap.congr_fun ((row_injective A) ((shift p _).symm.trans (hc x)).symm)
  · rintro ⟨ht,hc⟩
    have eq1 : solveMove P Q p.quad_eq (row D v.T) = row A r.T :=
      (shift p _).trans (congrArg _ (LinearMap.ext ht).symm)
    have eq2 : (solveMove P Q p.quad_eq).toLinearMap.comp
        (((row D).comp v.C).comp P.toLinearMap) = (row A).comp r.C :=
      LinearMap.ext fun x => (shift p (v.C (P x))).trans (congrArg _ (LinearMap.ext (hc x)).symm)
    exact congrArg₂ Tensor.mk eq1 eq2

end Tensor

open Tensor

abbrev Mark (s : Family d e) := {m : Tensor s // m.good}
abbrev Rooms (m : Mark s) (h : ℕ) := {U : Planes s h // m.val.core ≤ U.val}
abbrev Flags (s : Family d e) (h : ℕ) := Σ m : Mark s, Rooms m h

namespace Flags

theorem space (U : Planes s h) : LinearMap.range (row (datum U)) = U.val :=
  (row_range _).trans (pair_range U)

theorem realize (f : Flags s h) :
    ∃ r : Next (datum f.2.val) 1, ofNext _ r = f.1.val :=
  (occurs _ _).mpr ⟨f.1.property, f.2.property.trans_eq (space _).symm⟩

noncomputable def based (f : Flags s h) : Frame d e h 1 :=
  ⟨datum f.2.val,(realize f).choose⟩

theorem based_eq (f : Flags s h) : ofNext (datum f.2.val) (based f).2 = f.1.val :=
  (realize f).choose_spec

theorem lift_iff (U : Planes s h) (V' : Planes t h) (P : First d) (Q : First e)
    (hq : ∀ x, Q (quad s x) = quad t (P x)) :
    (∃ Z, (datum U).Admits (datum V') (P,Q,Z)) ↔
      V'.val.map (solveMove P Q hq).toLinearMap = U.val := by
  have aux {W : Planes s h} {Z} (p : (datum W).Admits (datum V') (P,Q,Z)) :
      V'.val.map (solveMove P Q hq).toLinearMap = W.val := by
    rw [← space V',← space W]
    exact range_shift p
  refine ⟨fun ⟨_,p⟩ => aux p,fun hmap => ?_⟩
  obtain ⟨W,Z,p⟩ := lift_parent s (datum V') P Q hq
  have : W = U := Subtype.ext ((aux p).symm.trans hmap)
  subst U
  exact ⟨Z,p⟩

theorem link_iff (f : Flags s h) (g : Flags t h) (P : First d) (Q : First e)
    (hq : ∀ x, Q (quad s x) = quad t (P x)) :
    Link (based f) (based g) P ↔
      pull P Q hq g.1.val = f.1.val ∧
      g.2.val.val.map (solveMove P Q hq).toLinearMap = f.2.val.val := by
  constructor
  · rintro ⟨R,Z,u,p,hT,hC⟩
    have : R = Q := middle_match_unique s t P R Q p.quad_eq hq
    subst R
    refine ⟨?_,(lift_iff _ _ P Q hq).mp ⟨Z,p⟩⟩
    rw [← based_eq g,← based_eq f]
    exact (pull_iff p _ _).mpr
      ⟨fun z => congrArg Multiplicative.toAdd ((top_id u _).symm.trans (hT z)),
       fun x z => congrArg Multiplicative.toAdd ((top_id u _).symm.trans (hC x z))⟩
  · rintro ⟨hm,hU⟩
    obtain ⟨Z,p⟩ := (lift_iff _ _ P Q hq).mpr hU
    rw [← based_eq g,← based_eq f] at hm
    obtain ⟨ht,hc⟩ := (pull_iff p (based f).2 (based g).2).mp hm
    exact ⟨Q,Z,MulEquiv.refl _,p,fun z => congrArg Multiplicative.ofAdd (ht z),
      fun x z => congrArg Multiplicative.ofAdd (hc x z)⟩

#print axioms lift_iff
#print axioms link_iff
end Flags
end Gruppen2048.Binary.Fourth.Layer.Switch
