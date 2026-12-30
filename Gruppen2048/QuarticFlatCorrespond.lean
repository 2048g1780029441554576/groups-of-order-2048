module

public import Gruppen2048.QuarticFlatExistence

/-! Transport of middle data is necessary for two sheets to be related, even after correction. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third

variable {d e : ℕ} {a a' : Base d e} {b : Pattern a} {b' : Pattern a'}
    {g : BasisChange d} {B : BasisChange e} {j : a.Q → a.Q → F} {k : a'.Q → a'.Q → F}

structure Correspond (b : Pattern a) (b' : Pattern a') (g : BasisChange d) (B : BasisChange e) : Prop where
  char : ∀ x, a'.C (g x) = a.C x
  preserves : ∀ x, B (quad a.S x) = quad a'.S (g x)
  axis : B b.r = b'.r
  square : ∀ w, b'.c (B w) (B w) = b.c w w
  mark : ∀ v, a.C v = 0 → b'.n (g v) = b.n v

theorem boundary_data {P : a.Q ≃* a'.Q} (hd : a.Boundary (fun x y => j x y - k (P x) (P y)))
    (hm : ∀ w, P (firstFactor a.S w) = firstFactor a'.S (B w)) :
    (∀ v, a'.middleSquare k (B v) = a.middleSquare j v) ∧
    ∀ r x, a.c x = 0 → a'.mix k (B r) (P x) = a.mix j r x := by
  obtain ⟨f,hf,he⟩ := hd
  constructor
  · intro v
    have hh := he _ _ (a.kills (a.first v)) (a.kills (a.first v))
    dsimp only at hh
    rw [hm,coboundary_square] at hh
    change a.middleSquare j v - a'.middleSquare k (B v) =
      f (firstFactor a.S (quad a.S 0)) at hh
    rw [quad_zero,show firstFactor a.S 0 = 1 from rfl,hf] at hh
    exact (sub_eq_zero.mp hh).symm
  intro r x hx
  have hh := he _ x (a.kills (a.first r)) hx
  have ht := he x _ hx (a.kills (a.first r))
  dsimp only at hh ht
  rw [hm] at hh ht
  have hz := mix_coboundary f r x
  unfold mix skewBit at hz ⊢
  linear_combination -hh - ht - hz

theorem necessary (he : e = 3) (hj : b.Realizes j) (hk : b'.Realizes k)
    (hu : Code.Over ⟨a,j,hj.1,hj.strong⟩ ⟨a',k,hk.1,hk.strong⟩ g) :
    ∃ B, Correspond b b' g B := by
  obtain ⟨P,hp,hc,hd⟩ := Code.compare_iff.mp hu
  obtain ⟨B,hm,hq⟩ := tap_map (a := a) (b := a') (P := P) hp
  obtain ⟨hs,hx⟩ := boundary_data (j := j) (k := k) (P := P) hd hm
  have hr : B b.r = b'.r := by
    have hr' : alternating hk.1 (B b.r) = 0 := by
      apply LinearMap.ext
      intro v
      obtain ⟨w,rfl⟩ := B.surjective v
      change a'.mix k (B b.r) (firstFactor a'.S (B w)) = 0
      rw [← hm,hx _ _ (a.kills (a.first _)),hj.2.2 _ (a.kills (a.first _))]
      exact map_zero b.n
    apply ((hk.single.radical _ hk.single.middle_killed he hk.strong).mp hr').resolve_left
    intro hz
    have h0 := B.injective (hz.trans (map_zero B).symm)
    exact one_ne_zero (b.lr.symm.trans (by rw [h0,map_zero]))
  have htop : ∀ x : a.Q, (P x).2 = g x.2 := hp
  have hc' (x : a.Q) : a'.C (g x.2) = a.C x.2 :=
    (congrArg a'.C (htop x).symm).trans (hc x)
  refine ⟨B,fun x => hc' (0,x),hq,hr,fun w => ?_,fun v hv => ?_⟩
  · exact (hk.2.1 _).symm.trans ((hs _).trans (hj.2.1 _))
  let x : a.Q := (0,v)
  have hh := hx b.r x hv
  rw [hr,hk.2.2 _ ((hc x).trans hv),hj.2.2 x hv] at hh
  exact (congrArg b'.n (htop x).symm).trans hh

theorem fixed_iff_stable (he : e = 3) :
    Nonempty (b.Fixed g) ↔ ∃ B, b.Stable g B := by
  constructor
  · rintro ⟨⟨⟨u,j,hj,rfl⟩,hh⟩⟩
    obtain ⟨B,hB⟩ := necessary he hj hj ((Code.fixed_iff _ _).mp hh)
    exact ⟨B,hB.char,hB.preserves,hB.axis,hB.square,hB.mark⟩
  rintro ⟨B,hB⟩
  exact hB.exists_fixed he

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
