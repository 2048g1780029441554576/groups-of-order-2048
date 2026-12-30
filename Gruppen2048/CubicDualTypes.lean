module

public import Gruppen2048.CubicDualAction

/-! Die gemeinsame Äquivalenzrelation auf Tripeln und dualen
Parametern. Erst die Anzahl ihrer Klassen ist die Gruppenzahl. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

open Datum

variable {d e : ℕ}

abbrev DualLabel (d e : ℕ) := Σ A : Datum d e 1, A.DualParam

namespace DualLabel

def Related (a b : DualLabel d e) : Prop :=
  ∃ g, ∃ p : a.1.Admits b.1 g, p.dual a.2 = b.2

theorem Related.refl (a : DualLabel d e) : Related a a :=
  ⟨1,Admits.refl _,Admits.dual_one _⟩

theorem Related.symm {a b : DualLabel d e} (h : Related a b) : Related b a := by
  obtain ⟨g,p,hp⟩ := h
  refine ⟨g⁻¹,p.symm,(p.symm.dual_iff _ _).mpr ?_⟩
  intro t
  have hh := (p.dual_iff _ _).mp hp (changeColumns g.1.symm g.2.2.symm t)
  rw [changeColumns_symm_right] at hh
  exact hh.symm

theorem Related.trans {a b c : DualLabel d e} (h : Related a b) (j : Related b c) :
    Related a c := by
  obtain ⟨g,p,hp⟩ := h
  obtain ⟨k,q,hq⟩ := j
  exact ⟨k*g,p.trans q,by rw [p.dual_mul q,hp,hq]⟩

def rel (d e : ℕ) : Setoid (DualLabel d e) where
  r := Related
  iseqv := ⟨Related.refl,Related.symm,Related.trans⟩

abbrev Types (d e : ℕ) := Quotient (rel d e)

def cls (a : DualLabel d e) : Types d e := Quotient.mk _ a

theorem cls_eq (a b : DualLabel d e) : cls a = cls b ↔ Related a b := Quotient.eq

def project : Types d e → BaseTypes d e 1 :=
  Quotient.lift (fun a : DualLabel d e => a.1.baseClass) (by
    intro a b h
    obtain ⟨g,p,_⟩ := (show Related a b from h)
    exact p.baseClass_eq)

theorem same_class (A : Datum d e 1) (t : Types d e) (h : project t = A.baseClass) :
    ∃ y : A.DualParam, cls ⟨A,y⟩ = t := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep t
  obtain ⟨g,p⟩ := (baseClass_eq a.1 A).mp h
  exact ⟨p.dual a.2,((cls_eq _ _).mpr ⟨g,p,rfl⟩).symm⟩

theorem same_base (A : Datum d e 1) (y z : A.DualParam) :
    cls ⟨A,y⟩ = cls ⟨A,z⟩ ↔ Quotient.mk (MulAction.orbitRel A.stabilizer A.DualParam) y =
      Quotient.mk _ z := by
  rw [cls_eq,eq_comm (a := Quotient.mk (MulAction.orbitRel A.stabilizer A.DualParam) y),
    Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g,p,h⟩ => ⟨⟨g,p⟩,h⟩,fun ⟨g,h⟩ => ⟨g.val,g.property,h⟩⟩

theorem fiber_card (A : Datum d e 1) :
    Nat.card {t : Types d e // project t = A.baseClass} = Nat.card A.Orbits := by
  rw [← A.dual_orbit_card]
  let W := {t : Types d e // project t = A.baseClass}
  let f : A.DualOrbits → W := Quotient.lift
    (fun y : A.DualParam => (⟨cls ⟨A,y⟩,rfl⟩ : W))
    (fun y z h => Subtype.ext ((same_base A y z).mpr (Quotient.sound h)))
  have hi : Function.Injective f := by
    intro t u
    obtain ⟨y,rfl⟩ := Quotient.exists_rep t
    obtain ⟨z,rfl⟩ := Quotient.exists_rep u
    intro he
    exact (same_base A y z).mp (congrArg (fun w : W => w.val) he)
  have hs : Function.Surjective f := by
    rintro ⟨t,ht⟩
    obtain ⟨y,hy⟩ := same_class A t ht
    exact ⟨Quotient.mk _ y,Subtype.ext hy⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm

theorem profile_dual (hs : d+e+1 = 11) (hd : 0 < d) (he : 0 < e) :
    profileCount [d,e,1] = Nat.card (Types d e) := by
  let := Fintype.ofFinite (BaseTypes d e 1)
  have : Finite (Types d e) := Finite.of_surjective cls (fun t => Quotient.exists_rep t)
  rw [profile_orbit_sum hs hd he (by decide),card_total_fibers project]
  unfold orbitSum
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := fiber_card i.out
  rw [show i.out.baseClass = i from Quotient.out_eq i,i.out.orbit_card] at hi
  exact hi.symm

end DualLabel

end Gruppen2048.Binary.Third
