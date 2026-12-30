module

public import Gruppen2048.QuarticFlatSpace

/-! A bijection from the explicit quotient to the sheets with the specified middle data. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third

variable {d e : ℕ} {a : Base d e} {b : Pattern a} {j k : a.Q → a.Q → F}

theorem agree (he : e = 3) (hj : b.Realizes j) (hk : b.Realizes k) : a.Matches j k := by
  refine ⟨fun v => (hj.2.1 v).trans (hk.2.1 v).symm,fun r hr x hx => ?_⟩
  have hh := hk.single.radical r hk.single.middle_killed he hk.strong
  rcases hh.mp (LinearMap.ext hr) with h|h
  · rw [h,mix,mix,show firstFactor a.S 0 = 1 from rfl,skewBit,skewBit,
      hj.1.1 x hx,hj.1.2.1 x hx,hk.1.1 x hx,hk.1.2.1 x hx]
  · rw [h]
    exact (hj.2.2 x hx).trans (hk.2.2 x hx).symm

theorem correct_realizes (hj : b.Realizes j) {f} (hf : Normal f) :
    b.Realizes (fun x y => j x y + f x.2 y.2) := by
  refine ⟨hj.1.add (a.top_law hf),fun w => ?_,fun x hx => ?_⟩
  · change a.middleSquare j w + f 0 0 = _
    rw [hj.2.1,hf.left,add_zero]
  · change j (firstFactor a.S b.r) x + f 0 x.2 + (j x (firstFactor a.S b.r) + f x.2 0) = _
    rw [hf.left,hf.right,add_zero,add_zero]
    exact hj.2.2 x hx

abbrev Fibre (b : Pattern a) := {u : Code.Sheets d e //
  ∃ j, ∃ hj : b.Realizes j, Code.sheet ⟨a,j,hj.1,hj.strong⟩ = u}

abbrev Parameters (b : Pattern a) := Coeffs d ⧸ b.space

def point (hj : b.Realizes j) (q : Coeffs d) : b.Fibre :=
  ⟨Code.sheet (correct hj.1 hj.strong (Scalar.normal q)),
    _,correct_realizes hj (Scalar.normal q),rfl⟩

theorem point_eq (he : e = 3) (hj : b.Realizes j) (q r : Coeffs d) :
    point hj q = point hj r ↔ q - r ∈ b.space := by
  rw [Subtype.ext_iff,b.space_iff]
  change Code.sheet (correct hj.1 hj.strong (Scalar.normal q)) =
    Code.sheet (correct hj.1 hj.strong (Scalar.normal r)) ↔ _
  rw [hj.single.slack he hj.strong (Scalar.normal q) (Scalar.normal r)]
  refine exists_congr fun t => exists_congr fun c => forall_congr' fun x =>
    forall_congr' fun hx => ?_
  have hs : hj.single.s = b.c b.r b.r := hj.2.1 _
  rw [hs,Scalar.sub]
  rfl

theorem point_onto (he : e = 3) (hj : b.Realizes j) : Function.Surjective (point hj) := by
  rintro ⟨u,k,hk,rfl⟩
  obtain ⟨f,hf,hu⟩ := matches_sheet hk.1 hk.strong hj.1 hj.strong (agree he hk hj)
  obtain ⟨q,hq⟩ := Scalar.represent hf
  refine ⟨q,Subtype.ext ?_⟩
  exact ((hj.single.slack he hj.strong (Scalar.normal q) hf).mpr
    ⟨0,0,fun x _ => by rw [hq]; change Scalar.value q x - Scalar.value q x = _; simp⟩).trans hu.symm

noncomputable def parametrize (he : e = 3) (hj : b.Realizes j) : b.Parameters ≃ b.Fibre := by
  let f : b.Parameters → b.Fibre := Quotient.lift (point hj)
    (fun q r h => (point_eq he hj q r).mpr ((Submodule.Quotient.eq _).mp (Quotient.sound h)))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    obtain ⟨q,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨r,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact fun h => (Submodule.Quotient.eq _).mpr ((point_eq he hj q r).mp h)
  · intro x
    obtain ⟨q,rfl⟩ := point_onto he hj x
    exact ⟨Submodule.Quotient.mk q,rfl⟩

theorem fibre_card (he : e = 3) (b : Pattern a) :
    Nat.card b.Fibre = 2 ^ (Module.finrank F (Coeffs d) - Module.finrank F b.space) := by
  obtain ⟨j,hj⟩ := b.realize
  rw [← Nat.card_congr (parametrize he hj),Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod]
  have h := b.space.finrank_quotient_add_finrank
  exact congrArg (2^·) (by unfold Parameters; omega)

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
