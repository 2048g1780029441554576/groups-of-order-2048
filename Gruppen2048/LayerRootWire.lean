module

public import Gruppen2048.LayerRootJoin
public import Gruppen2048.CubicSupportBase

/-! Compact descriptions of both pairs of linear and bilinear maps. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Pairing Third.Support Orb

variable {d e h k : ℕ} {s : Family d e} {cs : List (List ℕ)}

structure Wire where
  sq : List ℕ
  act : List (List ℕ)

structure Wire.Fits (w : Wire) (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h) : Prop where
  sq : Table1 S w.sq
  act : Table2 B w.act

def Wire.valid (w : Wire) (d e h : ℕ) :=
  Nat.beq w.sq.length e && shapeOk d e w.act &&
    Nat.beq (boundedRank h (w.sq ++ w.act.flatten)) h

noncomputable def Wire.ops (w : Wire) (hv : w.valid d e h = true) : Ops d e h := by
  have hw := hv
  simp only [valid,Bool.and_eq_true,Nat.beq_eq] at hw
  obtain ⟨⟨hs,hb⟩,hf⟩ := hw
  exact ⟨line1 e h w.sq,line2 d e h w.act,
    full_ok (line1_ok hs) (line2_ok (shape_ok hb).1 (shape_ok hb).2) hf⟩

theorem Wire.fits (w : Wire) (hv : w.valid d e h = true) :
    w.Fits (w.ops hv).S (w.ops hv).B := by
  have ht := hv
  simp only [valid,Bool.and_eq_true,Nat.beq_eq] at ht
  exact ⟨line1_ok ht.1.1,line2_ok (shape_ok ht.1.2).1 (shape_ok ht.1.2).2⟩

def Wire.lower (w : Wire) (d e h : ℕ) (cs : List (List ℕ)) :=
  w.valid d e h && compatOk d e ⟨cs,w.sq,w.act,[],[]⟩

noncomputable def Wire.dat (w : Wire) (hc : Table2 (crossMap s) cs)
    (hv : w.lower d e h cs = true) : Datum d e h :=
  let v := (Bool.and_eq_true_iff.mp hv).1
  let a := w.ops v
  ⟨s,a.S,a.B,compat_ok (D := ⟨cs,w.sq,w.act,[],[]⟩) hc (w.fits v).sq (w.fits v).act
    (Bool.and_eq_true_iff.mp hv).2,a.full⟩

theorem Wire.dat_fits (w : Wire) (hc : Table2 (crossMap s) cs) (hv : w.lower d e h cs = true) :
    w.Fits (w.dat hc hv).S (w.dat hc hv).B := w.fits (Bool.and_eq_true_iff.mp hv).1

structure Cap where
  w : Wire
  alt : List (List ℕ)

def Cap.ok (v : Cap) (d e h k : ℕ) (cs : List (List ℕ)) (u : Wire) :=
  v.w.valid d h k && shapeOk e e v.alt &&
  ((List.range (2^e)).all fun y => Nat.beq (bil2 v.alt y y) 0) &&
  ((List.range (2^d)).all fun x => (List.range e).all fun j =>
    let b := bil2 u.act x (2^j)
    let a := applyBits v.w.sq b
    Nat.beq (bil2 v.w.act x u.sq[j]!) a &&
      Nat.beq (bil2 v.alt (bil2 cs x x) (2^j)) (a ^^^ bil2 v.w.act x b))

variable {A : Datum d e h} {u : Wire}

theorem Cap.laws (v : Cap) (hc : Table2 (crossMap A.s) cs) (hu : u.Fits A.S A.B)
    {T : Vec h →ₗ[F] Vec k} {C : ActionData d h k} {D : ActionData e e k}
    (ht : v.w.Fits T C) (ha : Table2 D v.alt) (hv : v.ok d e h k cs u = true) :
    Equations A.s A.S A.B T C D := by
  simp only [ok,Bool.and_eq_true,List.all_eq_true,Nat.beq_eq,List.mem_range] at hv
  have step (x : Vec d) (j : Fin e) :
      C x (A.S (unit j)) = T (A.B x (unit j)) ∧
      D (quad A.s x) (unit j) = T (A.B x (unit j)) + C x (A.B x (unit j)) := by
    obtain ⟨i,rfl⟩ := (unpack_bijective d).surjective x
    obtain ⟨h1,h2⟩ := hv.2 i.val i.isLt j.val j.isLt
    have e1 := congrArg (unpack k) h1
    have e2 := congrArg (unpack k) h2
    rw [ht.act.apply,← hu.sq.eq j,ht.sq.apply,hu.act.apply,deltaWords_unpack_pow j] at e1
    simp only [unpack_xor,ha.apply,hc.apply,ht.sq.apply,ht.act.apply,hu.act.apply,
      deltaWords_unpack_pow j,crossMap_apply] at e2
    exact ⟨e1,e2⟩
  constructor
  · intro y
    obtain ⟨i,rfl⟩ := (unpack_bijective e).surjective y
    rw [← ha.apply,hv.1.2 i.val i.isLt,unpack_zero]
  · intro x y
    have eq : (C x).comp A.S = T.comp (A.B x) := by
      apply lift_hom_ext
      intro j
      rw [← Interval.unit_single_id]
      exact (step x j).1
    exact LinearMap.congr_fun eq y
  · intro x y
    have eq : D (quad A.s x) = T.comp (A.B x) + (C x).comp (A.B x) := by
      apply lift_hom_ext
      intro j
      rw [← Interval.unit_single_id]
      exact (step x j).2
    exact LinearMap.congr_fun eq y

noncomputable def Cap.next (v : Cap) (hc : Table2 (crossMap A.s) cs) (hu : u.Fits A.S A.B)
    (hv : v.ok d e h k cs u = true) : Next A k :=
  let hw := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).1
  let ht := (Bool.and_eq_true_iff.mp hw).1
  let ha := shape_ok (Bool.and_eq_true_iff.mp hw).2
  let b := v.w.ops ht
  ⟨b.S,b.B,line2 e e k v.alt,b.full,
    v.laws hc hu (v.w.fits ht) (line2_ok ha.1 ha.2) hv⟩

theorem Cap.fits (v : Cap) (hc : Table2 (crossMap A.s) cs) (hu : u.Fits A.S A.B)
    (hv : v.ok d e h k cs u = true) :
    v.w.Fits (v.next hc hu hv).T (v.next hc hu hv).C :=
  v.w.fits (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).1).1

#print axioms Wire.dat
#print axioms Cap.next

end Gruppen2048.Binary.Fourth.Layer.Root
