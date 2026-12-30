module

public import Gruppen2048.QuarticFlatIncCodes

/-! Intrinsic formulas for the three contributions of a fixed character. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {d m : ℕ} {P : BasisChange d} {g : List ℕ} {ps : Places}
    {C n : Covec d}

noncomputable def room {W : Type} [AddCommGroup W] [Module F W] (Y : Submodule F W) : ℕ :=
  2 ^ (Module.finrank F W - Module.finrank F Y)

noncomputable abbrev weight (P : BasisChange d) := tally (degree (D := drift P))

noncomputable def mid (P : BasisChange d) :=
  nulls (drift P) * hits (drift P) (LinearMap.range (drift P)) / 4 - weight P

noncomputable def high (P : BasisChange d) (C n : Covec d) :=
  room (LinearMap.range (shift P) ⊔ lines C n) *
    (nulls ((shift P).comp (lines C n).subtype) * Nat.card (Plane (drift P)) - weight P)

noncomputable def topHits (P : BasisChange d) (C : Covec d) :=
  nulls (shift P) * hits (drift P) ((LinearMap.range (shift P)).comap (pureLinear C))

noncomputable def innerHits (P : BasisChange d) (C : Covec d) :=
  nulls ((shift P).comp (space P C).subtype) *
    hits (drift P) (((space P C).map (shift P)).comap (pureLinear C))

noncomputable def large (P : BasisChange d) (C : Covec d) :=
  room (space P C) * ((topHits P C + innerHits P C)/4 - 2*weight P) / 2

noncomputable def middle (P : BasisChange d) (C n : Covec d) :=
  mid P * room (space P C ⊔ products n)

theorem mid_eq (hg : DualColumns P g) : (flags d g).intermediate = mid P := by
  have b := drift_correct hg
  rw [Flags.intermediate,b.dim,b.meet b.first.span (identity_cols _),b.fixed,b.weight,
    Submodule.comap_id]
  rfl

theorem high_eq (hp : GoodPlaces d m ps) (hg : DualColumns P g) (C n : Covec d) :
    (flags d g).small m ps (stepWords m ps g) (columns d ps (covecCode C)) (covecCode n) =
      high P C n := by
  have b := drift_correct hg
  have t := shift_cols hp hg
  have a := line_span hp C n
  dsimp only [Flags.small,high]
  rw [b.dim,(t.span.append a).rank,a.rank,(a.mapped t).rank,b.planes,b.weight,
    nulls_eq,LinearMap.range_comp,Submodule.range_subtype,room,dim_codec (coeffCodec hp)]

theorem large_eq (hp : GoodPlaces d m ps) (hg : DualColumns P g) (C : Covec d) :
    (flags d g).large m (stepWords m ps g) (columns d ps (covecCode C)) = large P C := by
  have b := drift_correct hg
  have t := shift_cols hp hg
  have c := product_cols hp C
  have a := t.span.append c.span
  dsimp only [Flags.large,large,topHits,innerHits]
  rw [b.meet t.span c,b.meet (a.mapped t) c,t.span.rank,a.rank,(a.mapped t).rank,b.weight,
    nulls_eq,nulls_eq,LinearMap.range_comp,Submodule.range_subtype,room,dim_codec (coeffCodec hp)]

theorem pair_eq_terms (hp : GoodPlaces d m ps) (hg : DualColumns P g) (C n : Covec d) :
    (flags d g).pair m ps (stepWords m ps g) (columns d ps (covecCode C)) (covecCode n) =
      middle P C n + high P C n := by
  have a := (shift_cols hp hg).span.append (product_cols hp C).span
  rw [Flags.pair,mid_eq hg,high_eq hp hg,(drift_correct hg).dim,
    (a.append (product_cols hp n).span).rank,middle,room,dim_codec (coeffCodec hp)]

end Gruppen2048.Binary.Fourth.Flat.Incidence
