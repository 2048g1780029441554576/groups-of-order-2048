module

public import Gruppen2048.QuarticFlatManyIsometry

/-! Transporting middle squares and radical marks and aligning the mixed commutators. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many

open Third Third.Pairing

variable {d e : ℕ} {a a' : Base d e} {p : Data a} {p' : Data a'}
    {g : BasisChange d} {B : BasisChange e} {j : a.Q → a.Q → F} {k : a'.Q → a'.Q → F}

structure Move (p : Data a) (p' : Data a') (g : BasisChange d) (B : BasisChange e) : Prop where
  char : ∀ x, a'.C (g x) = a.C x
  preserves : ∀ x, B (quad a.S x) = quad a'.S (g x)
  square : ∀ w, Scalar.value p'.q (B w) = Scalar.value p.q w
  mark : ∀ v, a.C v = 0 → ∀ w, polar p.q w = 0 → p'.n (g v) (B w) = p.n v w

def Realizes.code (hj : Realizes p j) : Code d e := ⟨a,j,hj.law,hj.strong⟩

theorem necessary (hj : Realizes p j) (hk : Realizes p' k)
    (hu : Code.Over hj.code hk.code g) : ∃ B, Move p p' g B := by
  obtain ⟨P,hp,hc,hd⟩ := Code.compare_iff.mp hu
  obtain ⟨B,hm,hq⟩ := tap_map (a := a) (b := a') (P := P) hp
  obtain ⟨hs,hx⟩ := Pattern.boundary_data (j := j) (k := k) (P := P) hd hm
  have ht : ∀ x : a.Q, (P x).2 = g x.2 := hp
  have hc' (x : a.Q) : a'.C (g x.2) = a.C x.2 :=
    (congrArg a'.C (ht x).symm).trans (hc x)
  have he (w) := (hk.square (B w)).symm.trans ((hs _).trans (hj.square _))
  refine ⟨B,fun x => hc' (0,x),hq,he,fun v hv w hw => ?_⟩
  let x : a.Q := (0,v)
  have hh := hx w x hv
  exact (congrArg (fun z => p'.n z (B w)) (ht x).symm).trans
    ((hk.mark _ (rad_map he hw) (P x) ((hc x).trans hv)).symm.trans
      (hh.trans (hj.mark _ hw x hv)))

theorem Realizes.matching {k : a.Q → a.Q → F} (hj : Realizes p j) (hk : Realizes p k) :
    a.Matches j k := by
  refine ⟨fun w => (hj.square w).trans (hk.square w).symm,fun r hr x hx => ?_⟩
  have h : polar p.q r = 0 := by rw [hk.alt]; exact LinearMap.ext hr
  rw [hj.mark r h x hx,hk.mark r h x hx]

theorem Move.pull (h : Move p p' g B) (hk : Realizes p' k) :
    ∃ P : a.Q ≃* a'.Q, Above P g ∧ (∀ x, a'.c (P x) = a.c x) ∧
      (∀ w, P (firstFactor a.S w) = firstFactor a'.S (B w)) ∧
      Realizes p (fun x y => k (P x) (P y)) := by
  obtain ⟨P,hp,hm⟩ := lift_pair h.preserves
  have hc (x) : a'.c (P x) = a.c x := by rw [Base.c,hp,h.char]; rfl
  refine ⟨P,hp,hc,hm,⟨fun x hx => ?_,fun x hx => ?_,fun x y z hx hy hz => ?_⟩,
    fun w => ?_,fun w hw x hx => ?_⟩
  · dsimp only; rw [map_one]; exact hk.law.1 _ ((hc x).trans hx)
  · dsimp only; rw [map_one]; exact hk.law.2.1 _ ((hc x).trans hx)
  · dsimp only; rw [map_mul,map_mul]
    exact hk.law.2.2 _ _ _ ((hc x).trans hx) ((hc y).trans hy) ((hc z).trans hz)
  · simp only [middleSquare,hm]
    exact (hk.square _).trans (h.square _)
  simp only [mix,skewBit,hm]
  exact (hk.mark _ (rad_map h.square hw) _ ((hc x).trans hx)).trans
    ((congrArg (fun z => p'.n z (B w)) (hp x)).trans (h.mark _ hx _ hw))

theorem Move.align (h : Move p p' g B) (hj : Realizes p j) (hk : Realizes p' k) :
    ∃ P : a.Q ≃* a'.Q, Above P g ∧ (∀ x, a'.c (P x) = a.c x) ∧
      (∀ w, P (firstFactor a.S w) = firstFactor a'.S (B w)) ∧
      ∀ w x, a.c x = 0 → a'.mix k (B w) (P x) = a.mix j w x := by
  obtain ⟨P,hp,hc,hm,hl⟩ := h.pull hk
  obtain ⟨T,hT⟩ := match_shear hj.law hl.law (hj.matching hl)
  refine ⟨(a.shear T).trans P,fun x => hp _,fun x => hc _,fun w => ?_,fun w x hx => ?_⟩
  · rw [MulEquiv.trans_apply,shear_tap,hm]
  have hh := hT w x hx
  rw [mix_sub] at hh
  simp only [mix,skewBit,shear_tap,hm] at hh
  exact (sub_eq_zero.mp hh).symm

end Gruppen2048.Binary.Fourth.Flat.Base.Many
