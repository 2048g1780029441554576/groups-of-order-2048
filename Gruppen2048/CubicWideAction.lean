module

public import Gruppen2048.CubicWideBase

/-! The action on tensor families together with their affine lift classes.
The transition on the middle layer is unique. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Datum

variable {d e h : ℕ}

noncomputable def Base.rep (a : Base d e h) : Datum d e h := (forget_onto a).choose

theorem Base.forget_rep (a : Base d e h) : forget a.rep = a := (forget_onto a).choose_spec

theorem transition (a b : Base d e h) (g : Changes d h) :
    g • a = b ↔ ∃ Q : First e, a.rep.Admits b.rep (g.1,Q,g.2) := by
  rw [← move_iff,a.forget_rep,b.forget_rep]

theorem unique {A D : Datum d e h} {P : First d} {Q R : First e} {Z : First h}
    (p : A.Admits D (P,Q,Z)) (q : A.Admits D (P,R,Z)) : Q = R :=
  middle_match_unique A.s D.s P Q R p.quad_eq q.quad_eq

abbrev Sheet (d e h : ℕ) := Σ a : Base d e h, a.rep.space

def Pass (g : Changes d h) (x y : Sheet d e h) : Prop :=
  ∃ Q : First e, ∃ p : x.1.rep.Admits y.1.rep (g.1,Q,g.2), p.run x.2 = y.2

variable {x y z : Sheet d e h} {g k : Changes d h}

theorem Pass.base (p : Pass g x y) : g • x.1 = y.1 := by
  obtain ⟨Q,hp,_⟩ := p
  exact (transition _ _ _).mpr ⟨Q,hp⟩

theorem Pass.refl (x : Sheet d e h) : Pass 1 x x :=
  ⟨1,Admits.refl _,Admits.run_one _ _⟩

theorem Pass.trans (p : Pass g x y) (q : Pass k y z) : Pass (k*g) x z := by
  obtain ⟨Q,hp,he⟩ := p
  obtain ⟨R,hq,hf⟩ := q
  exact ⟨R*Q,hp.trans hq,(hp.run_mul hq _).trans ((congrArg hq.run he).trans hf)⟩

theorem Pass.symm (p : Pass g x y) : Pass g⁻¹ y x := by
  obtain ⟨Q,hp,he⟩ := p
  refine ⟨Q⁻¹,hp.symm,?_⟩
  rw [← he,← hp.run_mul hp.symm]
  generalize_proofs h
  simp only [inv_mul_cancel]
  exact Admits.run_one _ _

theorem Pass.eq (p : Pass 1 x y) : x = y := by
  obtain ⟨a,x⟩ := x
  obtain ⟨b,y⟩ := y
  have he : a = b := (one_smul _ a).symm.trans p.base
  subst b
  obtain ⟨Q,hp,hx⟩ := p
  have hQ : Q = 1 := unique hp (Admits.refl _)
  subst Q
  exact congrArg (Sigma.mk a) ((Admits.run_one _ _).symm.trans hx)

theorem Pass.unique (p : Pass g x y) (q : Pass g x z) : y = z :=
  Pass.eq (by simpa only [mul_inv_cancel] using p.symm.trans q)

theorem exists_pass (g : Changes d h) (x : Sheet d e h) : ∃ y, Pass g x y := by
  obtain ⟨Q,p⟩ := (transition x.1 (g • x.1) g).mp rfl
  exact ⟨⟨_,p.run x.2⟩,Q,p,rfl⟩

noncomputable instance sheetAction (d e h : ℕ) : MulAction (Changes d h) (Sheet d e h) where
  smul g x := (exists_pass g x).choose
  one_smul x := (exists_pass 1 x).choose_spec.eq.symm
  mul_smul g k x := (exists_pass (g*k) x).choose_spec.unique
    ((exists_pass k x).choose_spec.trans (exists_pass g _).choose_spec)

theorem smul_iff (g : Changes d h) (x y : Sheet d e h) : g • x = y ↔ Pass g x y :=
  ⟨by rintro rfl; exact (exists_pass g x).choose_spec,
    (exists_pass g x).choose_spec.unique⟩

theorem smul_base (g : Changes d h) (x : Sheet d e h) : (g • x).1 = g • x.1 :=
  ((smul_iff g x _).mp rfl).base.symm

abbrev Types (d e h : ℕ) := Quotient (MulAction.orbitRel (Changes d h) (Sheet d e h))

noncomputable def coeffs (x : Sheet d e h) : Pair d → Vec h :=
  (x.1.rep.point_onto x.2).choose

theorem point_coeffs (x : Sheet d e h) : x.1.rep.point (coeffs x) = x.2 :=
  (x.1.rep.point_onto x.2).choose_spec

noncomputable def label (x : Sheet d e h) : Label.Types d e h :=
  Quotient.mk _ (x.1.rep,coeffs x)

theorem label_eq (x y : Sheet d e h) :
    label x = label y ↔ ∃ g : Changes d h, g • x = y := by
  rw [label,label,type_eq_iff]
  constructor
  · rintro ⟨⟨P,Q,Z⟩,hs⟩
    refine ⟨(P,Z),(smul_iff _ _ _).mpr ⟨Q,hs.admits,?_⟩⟩
    exact (congrArg hs.admits.run (point_coeffs x).symm).trans
      ((hs.admits.run_point hs).trans (point_coeffs y))
  · rintro ⟨g,hg⟩
    obtain ⟨Q,hp,he⟩ := (smul_iff _ _ _).mp hg
    refine ⟨(g.1,Q,g.2),(hp.run_iff _ _).mp ?_⟩
    rw [point_coeffs,point_coeffs,he]

theorem label_onto : Function.Surjective (label (d := d) (e := e) (h := h)) := by
  intro t
  obtain ⟨⟨A,u⟩,rfl⟩ := Quotient.exists_rep t
  let a := forget A
  obtain ⟨Q,hp⟩ := (move_iff A a.rep 1).mp ((one_smul _ _).trans a.forget_rep.symm)
  let x : Sheet d e h := ⟨a,hp.run (A.point u)⟩
  refine ⟨x,Eq.symm ((type_eq_iff A a.rep u (coeffs x)).mpr ?_)⟩
  exact ⟨_,(hp.run_iff _ _).mp (point_coeffs x).symm⟩

theorem orbit_iff (x y : Sheet d e h) :
    Quotient.mk (MulAction.orbitRel (Changes d h) (Sheet d e h)) x =
      Quotient.mk _ y ↔ label x = label y := by
  rw [eq_comm,Quotient.eq,MulAction.orbitRel_apply,MulAction.mem_orbit_iff,label_eq]

noncomputable def forgetClass : Types d e h → Label.Types d e h :=
  Quotient.lift label fun x y hxy => (orbit_iff x y).mp (Quotient.sound hxy)

theorem profile_types (hs : d+e+h = 11) (hd : 0 < d) (he : 0 < e) (hh : 0 < h) :
    profileCount [d,e,h] = Nat.card (Types d e h) := by
  rw [profile_three hs hd he hh]
  have hi : Function.Injective (forgetClass (d := d) (e := e) (h := h)) := by
    intro x y
    obtain ⟨a,rfl⟩ := Quotient.exists_rep x
    obtain ⟨b,rfl⟩ := Quotient.exists_rep y
    exact (orbit_iff a b).mpr
  have ht : Function.Surjective (forgetClass (d := d) (e := e) (h := h)) := by
    intro t
    obtain ⟨x,rfl⟩ := label_onto t
    exact ⟨Quotient.mk _ x,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective forgetClass ⟨hi,ht⟩)).symm

#print axioms profile_types

end Gruppen2048.Binary.Third.Wide
