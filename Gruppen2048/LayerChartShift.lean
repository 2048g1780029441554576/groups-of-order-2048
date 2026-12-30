module

public import Gruppen2048.LayerIncrement

/-! Der obere Parameter darf vor dem Sektionswechsel auf der Quellseite stehen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

def bump (r : Next A k) (t : Sheet r) (q : Pair d → Vec k) : Sheet r :=
  fun x y => t x y + carrierInc r.T (bil q x.2 y.2)

namespace Seed

variable (s : Seed r) {v u : Sheet r}

theorem locate (x : Lower r) (hv : Increment r x.val v) :
    ∃ (l : Gauge r) (p : Pair d → Vec k),
      rewrite r (s.t+v) l = s.start.lifted x p := by
  obtain ⟨b,_,hb⟩ : ∃ b, b 1 = 0 ∧ s.start.t = rewrite r s.t b := s.normalized.choose_spec
  obtain ⟨l,p,hl,he⟩ := hv.coordinates s.start x
  refine ⟨b+l,p,?_⟩
  rw [← he,hb]
  funext a z
  simp only [rewrite,Pi.add_apply,map_add]
  abel

theorem locate_bump {x : Lower r} {l : Gauge r} {p : Pair d → Vec k}
    (he : rewrite r (s.t+v) l = s.start.lifted x p) (q : Pair d → Vec k) :
    rewrite r (bump r (s.t+v) q) l = s.start.lifted x (p+q) := by
  funext a z
  have hh := congrFun (congrFun he a) z
  simp only [rewrite,Start.lifted,bil,Pi.add_apply] at hh
  simp only [rewrite,bump,Start.lifted,bil,Pi.add_apply,smul_add,Finset.sum_add_distrib,map_add]
  rw [← add_assoc,← hh]
  abel

open Start

theorem move {x y : Lower r} (hv : Increment r x.val v) (hu : Increment r y.val u)
    {P : Sym r} {b : Change r} (hP : b.P = P.val) {f : Gauge r} {q : Pair d → Vec k}
    (he : b.Rel (bump r (s.t+v) q) (s.t+u) f) :
    ∃ p l, P • s.start.classOf (x,p) = s.start.classOf (y,l) := by
  obtain ⟨a,p,hp⟩ := s.locate x hv
  obtain ⟨c,l,hl⟩ := s.locate y hu
  have hh := he.gauge a c
  rw [s.locate_bump hp,hl] at hh
  exact ⟨p+q,l,(smul_iff P _ _).mpr (hP ▸ hh.step)⟩

theorem fixed {x : Lower r} (hv : Increment r x.val v)
    {P : Sym r} {b : Change r} (hP : b.P = P.val) {f : Gauge r} {q : Pair d → Vec k}
    (he : b.Rel (bump r (s.t+v) q) (s.t+v) f) :
    ∃ l, P • s.start.classOf (x,l) = s.start.classOf (x,l+q) := by
  obtain ⟨a,p,hp⟩ := s.locate x hv
  have hh := he.gauge a a
  rw [s.locate_bump hp,hp] at hh
  refine ⟨p+q,?_⟩
  rw [add_assoc,show q+q=0 from funext fun _ => twice _,add_zero]
  exact (smul_iff P _ _).mpr (hP ▸ hh.step)

#print axioms fixed

end Seed
end Gruppen2048.Binary.Fourth.Layer
