module

public import Gruppen2048.LayerIncCheck
public import Gruppen2048.CubicSupportCode

/-! Die Bilder der V-Erzeuger dürfen beliebige W-Komponenten haben. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Probe

theorem on_generators (s : Family d e) (P : First d) (Q : First e)
    (hq : ∀ x, Q (quad s x) = quad s (P x)) (a : Fin d → Vec e) :
    ∃ j : Twist s ≃* Twist s, (∀ x, (j x).2 = P x.2) ∧
      (∀ w, j (firstFactor s w) = firstFactor s (Q w)) ∧
      ∀ i, j (genH s i) = (a i,P (unit i)) := by
  let c := fun x y => Q (cross s x y) - cross s (P x) (P y)
  have hc : ∀ x y z, c x y + c (x+y) z = c y z + c x (y+z) := by
    intro x y z
    simp only [c,map_add,cross_split_left,cross_split_right]
    abel
  obtain ⟨l,h0,hl⟩ := split_diagonal c (by simp [c,cross]) (by simp [c,cross]) hc
    (fun x => sub_eq_zero.mpr (hq x))
  let m := combine (fun i => a i - l (unit i))
  let v := fun x => l x + m x
  let j : Twist s ≃* Twist s := {
    toFun x := (Q x.1 + v x.2,P x.2)
    invFun y := (Q.symm (y.1 - v (P.symm y.2)),P.symm y.2)
    left_inv x := by simp; rfl
    right_inv x := by simp; rfl
    map_mul' x y := by
      refine Prod.ext ?_ (map_add P x.2 y.2)
      change Q (x.1+y.1+cross s x.2 y.2) + v (x.2+y.2) =
        Q x.1+v x.2+(Q y.1+v y.2)+cross s (P x.2) (P y.2)
      have hh := hl x.2 y.2
      simp only [v,map_add,eq_sub_of_add_eq' hh,c]
      abel }
  refine ⟨j,fun x => rfl,fun w => ?_,fun i => ?_⟩
  · change (Q w + (l 0 + m 0),P 0) = (Q w,0)
    rw [h0,map_zero,map_zero,add_zero,add_zero]
  · change (Q 0 + (l (unit i)+m (unit i)),P (unit i)) = _
    rw [map_zero,zero_add,show m (unit i) = a i - l (unit i) from combine_unit _ _,add_sub_cancel]

namespace Change

variable {Z : First h} {U : V k ≃* V k} {u : Vec h → Vec k}

structure LiftOK (T : Vec h →ₗ[F] Vec k) (Z : First h) (U : V k ≃* V k)
    (u : Vec h → Vec k) : Prop where
  zero : u 0 = 0
  add : ∀ x y, lin U (carrierTwist T x y) + u (x+y) =
    u x + u y + carrierTwist T (Z x) (Z y)

def make {P : First d} {j : Twist A.s ≃* Twist A.s}
    (hj : ∀ x, (j x).2 = P x.2)
    (hc : ∀ x z, lin U (r.C x z) = r.C (P x) (Z z))
    (hl : LiftOK r.T Z U u) : Change r where
  P := P
  Z := Z
  U := U
  j := j
  L := {
    toFun x := carrierPair r.T (Z (carrierBase x)) (lin U (carrierFibre x) + u (carrierBase x))
    map_zero' := by simp [hl.zero]; rfl
    map_add' x y := by
      apply carrier_ext
      · exact map_add Z _ _
      · simp only [carrierFibre_pair,carrierBase_pair,carrierFibre_add,carrierBase_add,map_add]
        rw [add_assoc _ (lin U (carrierTwist _ _ _)),hl.add]
        abel }
  fst := hj
  proj := fun _ => rfl
  inc := by
    intro z
    change carrierPair r.T (Z 0) (lin U z + u 0) = _
    rw [map_zero,hl.zero,add_zero]
    rfl
  action := hc

#print axioms make
#print axioms on_generators

end Change
end Gruppen2048.Binary.Fourth.Layer
