module

public import Gruppen2048.QuarticFlatTranslate
public import Gruppen2048.QuarticFlatParentMap

/-! Shear the parent lift so that it preserves the entire diagonal on the character kernel. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern.Origin

open Third

variable {d e : ℕ} {a : Base d e} {b : Pattern a} {g : BasisChange d}
    {B : BasisChange e} {L : Covec e} {R : b.Root g L} (o : Origin R)

theorem left (r : Vec e) (x : a.Q) (hx : a.c x = 0) :
    o.W (firstFactor a.S r * x) = r + o.W x := by
  have hh := o.mul (firstFactor a.S 0) x (a.kills (a.first _)) hx
  rw [o.middle,zero_add,show firstFactor a.S 0 = 1 from rfl,one_mul] at hh
  have h0 : R.f 0 x.2 • b.r = 0 := add_left_cancel (hh.symm.trans (add_zero _).symm)
  rw [o.mul _ _ (a.kills (a.first _)) hx,o.middle]
  change r + o.W x + R.f 0 x.2 • b.r = _
  rw [h0,add_zero]

def wanted (B : BasisChange e) (z : Vec e) (x : a.Q) :=
  B (o.W x) + b.n x.2 • z + R.t x.2 • b.r

theorem wanted_mul (s : b.Stable g B) (z : Vec e) (x y : a.Q)
    (hx : a.c x = 0) (hy : a.c y = 0) :
    o.wanted B z (x*y) = o.wanted B z x + o.wanted B z y + R.f (g x.2) (g y.2) • b.r := by
  have hh := congrArg (fun t : F => t • b.r) (R.comp.2.2 x.2 y.2 hx hy)
  simp only [add_smul] at hh
  unfold wanted
  rw [o.mul _ _ hx hy,map_add,map_add,map_smul,s.axis]
  change B (o.W x) + B (o.W y) + R.f x.2 y.2 • b.r + b.n (x.2+y.2) • z +
    R.t (x.2+y.2) • b.r = _
  rw [map_add,add_smul,add_right_comm _ (b.n x.2 • z + b.n y.2 • z),
    add_assoc (B (o.W x) + B (o.W y)),hh]
  abel

theorem adjust (s : b.Stable g B) (z : Vec e) :
    ∃ P : a.Q ≃* a.Q, Above P g ∧ (∀ x, a.c (P x) = a.c x) ∧
      (∀ w, P (firstFactor a.S w) = firstFactor a.S (B w)) ∧
      ∀ x, a.c x = 0 → o.W (P x) = o.wanted B z x := by
  obtain ⟨P,hp,hm⟩ := lift_pair s.preserves
  have hc (x) : a.c (P x) = a.c x := by rw [Base.c,hp,s.char]; rfl
  let u := fun x => o.wanted B z x - o.W (P x)
  have hu (w) : u (firstFactor a.S w) = 0 := by
    dsimp only [u,wanted]
    rw [hm,o.middle,o.middle]
    change B w + b.n 0 • z + R.t 0 • b.r - B w = _
    rw [map_zero,R.comp.1,zero_smul,zero_smul,add_zero,add_zero,sub_self]
  have ha (x y) (hx : a.c x = 0) (hy : a.c y = 0) : u (x*y) = u x + u y := by
    dsimp only [u]
    rw [o.wanted_mul s z x y hx hy,map_mul,o.mul _ _ ((hc x).trans hx) ((hc y).trans hy),hp,hp]
    abel
  obtain ⟨T,hT⟩ := a.factor_top u hu ha
  let D := T.comp g.symm.toLinearMap
  refine ⟨P.trans (a.shear D),fun x => hp x,fun x => hc x,fun w => ?_,fun x hx => ?_⟩
  · rw [MulEquiv.trans_apply,hm,shear_tap]
  rw [MulEquiv.trans_apply,shear_mul,central (a.first _),o.left _ _ ((hc x).trans hx),hp]
  change T (g.symm (g x.2)) + o.W (P x) = _
  rw [g.symm_apply_apply,← hT x hx]
  exact sub_add_cancel _ _

theorem preserve (he : e = 3) (s : b.Stable g B) (hl : L b.r = 1)
    (hi : b.c b.r b.r = 1 → ∀ w, L (B w) = L w) :
    ∃ P : a.Q ≃* a.Q, Above P g ∧ (∀ x, a.c (P x) = a.c x) ∧
      (∀ w, P (firstFactor a.S w) = firstFactor a.S (B w)) ∧
      ∀ x, a.c x = 0 → o.j (P x) (P x) = o.j x x := by
  obtain ⟨z,hz⟩ := o.squares he s hl hi
  obtain ⟨P,hp,hc,hm,hw⟩ := o.adjust s z
  exact ⟨P,hp,hc,hm,fun x hx => hz x hx _ (hp x) (hw x hx)⟩

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern.Origin
