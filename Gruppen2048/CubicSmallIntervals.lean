module

public import Gruppen2048.CubicSmallSlices

/-! Independent blocks of the same class can share the endpoint sum. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Ticket

open Pairing Wide

variable {d n e h i k a b x y z : ℕ} {ps : Places} {L : List Charts.Chart}
  {rs : List ℕ} {R : Ticket}

def Interval (f : ℕ → ℕ) (i j a : ℕ) : Prop := f i = a + f j

theorem piece (ha : R.quick d e h n ps rs ((L.drop i).take k) = a) :
    Interval (fun j => R.quick d e h n ps rs (L.drop j)) i (i+k) a :=
  merge ha rfl

theorem join {f : ℕ → ℕ} (ha : Interval f x y a) (hb : Interval f y z b) :
    Interval f x z (a+b) := by
  unfold Interval at *
  rw [ha,hb,Nat.add_assoc]

theorem finish {f : ℕ → ℕ} (ha : Interval f x y a) (hb : f y = b) : f x = a + b := by
  unfold Interval at ha
  rw [ha,hb]

#print axioms piece

end Gruppen2048.Binary.Third.Small.Ticket
