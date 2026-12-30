module

public import Gruppen2048.QuarticFlatManySpace

/-! Strata and fixed sheets for arbitrary radical dimension. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many

open Third Third.Pairing Code

variable {d e : ℕ} {a a' : Base d e} {p : Data a} {p' : Data a'}
    {g : BasisChange d} {B : BasisChange e} {j : a.Q → a.Q → F} {k : a'.Q → a'.Q → F}

noncomputable def Data.key (p : Data a) : Strata d e :=
  stratum (realize p).choose_spec.code.sheet

theorem Realizes.key (hj : Realizes p j) : p.key = stratum hj.code.sheet := by
  let hk := (realize p).choose_spec
  obtain ⟨f,hf,hu⟩ := matches_sheet hj.law hj.strong hk.law hk.strong (hj.matching hk)
  obtain ⟨q,hq⟩ := Scalar.represent hf
  refine stratum_eq.mpr ⟨q,?_⟩
  apply Eq.trans _ hu.symm
  apply (correct_eq hk.law hk.strong (Scalar.normal q) hf).mpr
  refine ⟨0,0,fun x hx => ?_⟩
  change Scalar.value q x.2 - f x.2 x.2 = _
  rw [hq,sub_self,adjustment,LinearMap.zero_apply,hk.square,diag_zero,
    hk.mark 0 (map_zero _) x hx,map_zero,LinearMap.zero_apply,zero_add,zero_add]

theorem Data.key_iff (p : Data a) (u : Sheets d e) :
    p.key = stratum u ↔ ∃ j, ∃ hj : Realizes p j, hj.code.sheet = u := by
  constructor
  · intro h
    obtain ⟨q,rfl⟩ := stratum_eq.mp h
    exact ⟨_,(realize p).choose_spec.offset (Scalar.normal q),rfl⟩
  rintro ⟨_,hj,rfl⟩
  exact hj.key

theorem key_eq : p.key = p'.key ↔ ∃ B, Move p p' 1 B := by
  obtain ⟨k,hk⟩ := realize p'
  rw [hk.key,p.key_iff]
  constructor
  · rintro ⟨j,hj,h⟩
    exact necessary hj hk (sheet_eq.mp h)
  rintro ⟨B,hB⟩
  obtain ⟨P,hp,hc,_,hj⟩ := hB.pull hk
  exact ⟨_,hj,sheet_eq.mpr ⟨P,0,hp,hc,rfl,fun x y _ _ => by
    change k (P x) (P y) + 0 = 0 + 0 + k (P x) (P y)
    rw [add_zero,zero_add,zero_add]⟩⟩

noncomputable abbrev Fixed (e : ℕ) (g : BasisChange d) := MulAction.fixedBy (Sheets d e) g

def Hit (g : BasisChange d) (s : Strata d e) :=
  ∃ x : Fixed e g, stratum x.val = s

theorem hit_iff : Hit g p.key ↔ ∃ B, Move p p g B := by
  constructor
  · rintro ⟨⟨u,hg⟩,hu⟩
    obtain ⟨j,hj,rfl⟩ := (p.key_iff u).mp hu.symm
    exact necessary hj hj ((Code.fixed_iff hj.code g).mp hg)
  rintro ⟨B,h⟩
  obtain ⟨o⟩ := origin_exists p
  exact ⟨⟨_,(Code.fixed_iff _ g).mpr (h.fixed o)⟩,o.realizes.key.symm⟩

noncomputable def Data.weight (p : Data a) (g : BasisChange d) : ℕ :=
  2 ^ Module.finrank F (Coeffs d ⧸ (p.space ⊔ LinearMap.range (changeCoeffs g 1 - LinearMap.id)))

abbrev Fibre (s : Strata d e) := {u : Sheets d e // s = stratum u}

noncomputable def point (hj : Realizes p j) (q : Coeffs d) : Fibre p.key :=
  ⟨Code.shift q hj.code.sheet,hj.key.trans (stratum_eq.mpr ⟨q,rfl⟩)⟩

noncomputable def parametrize (hj : Realizes p j) : (Coeffs d ⧸ p.space) ≃ Fibre p.key := by
  let f : (Coeffs d ⧸ p.space) → Fibre p.key := Quotient.lift (point hj)
    (fun q r h => Subtype.ext ((hj.offset_eq q r).mpr ((Submodule.Quotient.eq _).mp (Quotient.sound h))))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    obtain ⟨q,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨r,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact fun h => (Submodule.Quotient.eq _).mpr ((hj.offset_eq q r).mp (congrArg Subtype.val h))
  · rintro ⟨v,hv⟩
    obtain ⟨q,hq⟩ := stratum_eq.mp (hj.key.symm.trans hv)
    exact ⟨Submodule.Quotient.mk q,Subtype.ext hq⟩

end Gruppen2048.Binary.Fourth.Flat.Base.Many
