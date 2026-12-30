module

public import Gruppen2048.CubicMoves
public import Gruppen2048.Burnside

/-! Die Stabilisatorwirkung auf dem Quotienten nach den Scherungen
ist wohldefiniert. Dazu werden die Zeugen der Isomorphie komponiert. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

open Layers Layers.Model

variable {d e h : ℕ}

namespace Datum

variable {A D J : Datum d e h} {g k : Changes3 d e h} {a b c : Pair d → Vec h}

theorem Admits.exists_map (p : A.Admits D g) :
    ∃ F : A.space → D.space, ∀ a b, A.Sends D g a b → F (A.point a) = D.point b := by
  choose r hr using A.point_onto
  choose f hf using p.sends
  refine ⟨fun x => D.point (f (r x)),?_⟩
  intro a b q
  have he := (A.point_eq _ _).mp (hr (A.point a))
  have hs : A.Sends D g (r (A.point a)) b := by
    simpa only [mul_one] using he.trans q
  exact (hf _).target_unique hs

noncomputable def Admits.run (p : A.Admits D g) : A.space → D.space :=
  p.exists_map.choose

theorem Admits.run_point (p : A.Admits D g) (q : A.Sends D g a b) :
    p.run (A.point a) = D.point b := p.exists_map.choose_spec a b q

theorem Admits.run_iff (p : A.Admits D g) (a b : Pair d → Vec h) :
    p.run (A.point a) = D.point b ↔ A.Sends D g a b := by
  refine ⟨?_,fun q => p.run_point q⟩
  intro he
  obtain ⟨c,hc⟩ := p.sends a
  rw [p.run_point hc] at he
  simpa only [one_mul] using hc.trans ((D.point_eq _ _).mp he)

theorem Admits.run_one (A : Datum d e h) (x : A.space) :
    (Admits.refl A).run x = x := by
  obtain ⟨a,rfl⟩ := A.point_onto x
  exact (Admits.refl A).run_point (Sends.refl _ _)

theorem Admits.run_mul (p : A.Admits D g) (q : D.Admits J k) (x : A.space) :
    (p.trans q).run x = q.run (p.run x) := by
  obtain ⟨a,rfl⟩ := A.point_onto x
  obtain ⟨b,hb⟩ := p.sends a
  obtain ⟨c,hc⟩ := q.sends b
  rw [p.run_point hb,q.run_point hc,(p.trans q).run_point (hb.trans hc)]

def stabilizer (A : Datum d e h) : Subgroup (Changes3 d e h) where
  carrier := {g | A.Admits A g}
  one_mem' := Admits.refl _
  mul_mem' hg hk := Admits.trans hk hg
  inv_mem' hg := Admits.symm hg

instance stabilizer_finite (A : Datum d e h) : Finite A.stabilizer := by
  have := finite_basis d
  have := finite_basis e
  have := finite_basis h
  infer_instance

instance space_finite (A : Datum d e h) : Finite A.space :=
  Finite.of_surjective _ A.point_onto

noncomputable instance action (A : Datum d e h) : MulAction A.stabilizer A.space where
  smul g x := Admits.run (show A.Admits A g.val from g.property) x
  one_smul := Admits.run_one A
  mul_smul g k x := Admits.run_mul (show A.Admits A k.val from k.property)
    (show A.Admits A g.val from g.property) x

theorem smul_iff (A : Datum d e h) (g : A.stabilizer) (a b : Pair d → Vec h) :
    g • A.point a = A.point b ↔ A.Sends A g.val a b :=
  Admits.run_iff (show A.Admits A g.val from g.property) a b

abbrev Orbits (A : Datum d e h) := Quotient (MulAction.orbitRel A.stabilizer A.space)

noncomputable def orbit (A : Datum d e h) (a : Pair d → Vec h) : A.Orbits := Quotient.mk _ (A.point a)

theorem orbit_onto (A : Datum d e h) : Function.Surjective A.orbit := by
  intro x
  obtain ⟨w,rfl⟩ := Quotient.exists_rep x
  obtain ⟨a,rfl⟩ := A.point_onto w
  exact ⟨a,rfl⟩

theorem orbit_eq (A : Datum d e h) (a b : Pair d → Vec h) :
    A.orbit a = A.orbit b ↔ Label.Related (A,a) (A,b) := by
  rw [eq_comm,orbit,orbit,Quotient.eq,MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨f,l,hh⟩ := (A.smul_iff g a b).mp hg
    exact ⟨_,_,_,f,l,hh⟩
  · rintro ⟨P,Q,Z,f,l,hh⟩
    have hs : A.Sends A (P,Q,Z) a b := ⟨f,l,hh⟩
    let g : A.stabilizer := ⟨(P,Q,Z),hs.admits⟩
    exact ⟨g,(A.smul_iff g a b).mpr hs⟩

end Datum

end Gruppen2048.Binary.Third
