module

public import Gruppen2048.LayerDiscrepancy

/-! Gleichungen für den Wechsel der vier Schichten über einem festen
Rahmen. Die Differenz der Faktoren wird in Zielkoordinaten gebildet. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

abbrev Sheet (r : Next A k) := HFun A (Third.Carrier r.T)
abbrev Gauge (r : Next A k) := Twist A.s → Third.Carrier r.T

def defectLaw (r : Next A k) (t : Sheet r) :=
  ∀ x y z, diff t x y z = carrierInc r.T (r.C x.2 (carrierProj r.T (t y z)))

theorem system_law {t : Sheet r} {g} (ht : System r g t) : defectLaw r t := by
  intro x y z
  rw [ht.law,ht.proj]
  exact congrArg (carrierInc r.T) (zero_add _)

structure Change (r : Next A k) where
  P : First d
  Z : First h
  U : V k ≃* V k
  j : Twist A.s ≃* Twist A.s
  L : Third.Carrier r.T →+ Third.Carrier r.T
  fst : ∀ x, (j x).2 = P x.2
  proj : ∀ a, carrierProj r.T (L a) = Z (carrierProj r.T a)
  inc : ∀ u, L (carrierInc r.T u) = carrierInc r.T (lin U u)
  action : ∀ v w, lin U (r.C v w) = r.C (P v) (Z w)

namespace Change

variable (b : Change r)

def act (x : Vec d) : Third.Carrier r.T →+ Third.Carrier r.T :=
  (carrierInc r.T).comp ((r.C (b.P x)).toAddMonoidHom.comp (carrierProj r.T))

theorem act_eq (x : Vec d) (v) : b.act x v = carrierInc r.T (r.C (b.P x) (carrierProj r.T v)) := rfl

theorem twist (x : Vec d) (a) :
    b.L (carrierInc r.T (r.C x (carrierProj r.T a))) = b.act x (b.L a) := by
  rw [b.inc,b.action,b.act_eq,b.proj]

theorem killed (x : Vec d) (v) : carrierProj r.T (b.act x v) = 0 :=
  (standardLayers r.T).proj_inc _

def Rel (t u : Sheet r) (f : Gauge r) := ∀ x y,
  f (x*y) = f x + f y + b.act x.2 (f y) + (u (b.j x) (b.j y) - b.L (t x y))

def discrepancy (t u : Sheet r) (nt : Normal t) (nu : Normal u)
    (ht : defectLaw r t) (hu : defectLaw r u) :
    Presentation.Law A.s (Third.Carrier r.T) where
  c x y := u (b.j x) (b.j y) - b.L (t x y)
  act := b.act
  add := by intros; simp only [act_eq,map_add,LinearMap.add_apply]
  zero := by intros; simp [act_eq]
  nil := by intro x y a; rw [act_eq,b.killed,map_zero,map_zero]
  norm := ⟨fun x => by rw [map_one,nu.left,nt.left,map_zero,sub_zero],
    fun x => by rw [map_one,nu.right,nt.right,map_zero,sub_zero]⟩
  assoc x y z := by
    have hh := congrArg₂ (· - ·) (hu (b.j x) (b.j y) (b.j z)) (congrArg b.L (ht x y z))
    rw [b.fst,b.twist] at hh
    simp only [diff,map_add,map_sub] at hh
    simp only [diff,map_mul,map_sub]
    exact Eq.trans (by abel) hh

variable {b} {t u : Sheet r} {f : Gauge r}

theorem Rel.gauge (he : b.Rel t u f) (l m : Gauge r) :
    b.Rel (Seed.rewrite r t l) (Seed.rewrite r u m)
      (fun x => f x + m (b.j x) - b.L (l x)) := by
  intro x y
  have hm (x y) : carrierInc r.T (r.C (b.j x).2 (carrierProj r.T (m (b.j y)))) =
      b.act x.2 (m (b.j y)) := by rw [b.fst]; rfl
  simp only [Seed.rewrite,he x y,map_mul,map_sub,map_add,hm,b.twist]
  abel

theorem Rel.undo {l m : Gauge r}
    (he : b.Rel (Seed.rewrite r t l) (Seed.rewrite r u m) f) :
    b.Rel t u (fun x => f x - m (b.j x) + b.L (l x)) := by
  intro x y
  have hm (x y) : carrierInc r.T (r.C (b.j x).2 (carrierProj r.T (m (b.j y)))) =
      b.act x.2 (m (b.j y)) := by rw [b.fst]; rfl
  simp only [he x y,Seed.rewrite,map_mul,map_sub,map_add,hm,b.twist]
  abel

theorem Rel.factor {g g'} (he : b.Rel t u f) (ht : System r g t) (hu : System r g' u)
    (x y : Twist A.s) :
    b.Z ((parent A g).factor x y) + carrierProj r.T (f (x*y)) =
      carrierProj r.T (f x) + carrierProj r.T (f y) +
        (parent A g').factor (b.j x) (b.j y) := by
  rw [he x y,map_add,map_add,map_add,b.killed,map_sub,b.proj,ht.proj,hu.proj]
  abel

#print axioms discrepancy
#print axioms Rel.factor

end Change
end Gruppen2048.Binary.Fourth.Layer
