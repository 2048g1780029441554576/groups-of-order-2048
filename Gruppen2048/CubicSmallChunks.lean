module

public import Gruppen2048.CubicSmallQuick

/-! Split a large stabilizer into separate computations. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Certificate

open Pairing Wide Support

variable {d n e t h k : ℕ} {ps : Places} {L : List Charts.Chart}

theorem zip_sum {α : Type} (a : List α) (w f : α → ℕ) :
    (List.zipWith (· * ·) (a.map w) (a.map f)).sum = (a.map fun x => w x * f x).sum := by
  induction a with
  | nil => rfl
  | cons x a _ => simp

def weigh (C : Certificate n t) (d : ℕ) (xs : List ℕ) :=
  (List.zipWith (· * ·)
    (C.tickets.map fun a => (a.cls.all d (generators C.gens)).length) xs).sum /
    (C.allElements d).length

theorem single (C : Certificate n t) (hp : GoodPlaces d n ps) (hd : d ≤ 6)
    (hc : Charts.complete t h L = true) (hm : 0 < h*n)
    (hg : C.groupOk d e ps = true)
    (ht : (C.tickets.all fun a => a.ready d e t n ps C.rows) = true)
    {xs : List ℕ} (hv : (C.tickets.map fun a => a.quick d e h n ps C.rows L) = xs)
    (hw : C.weigh d xs = k) : Result hp e h [C.rows] k := by
  refine Certificate.fast hp hd hc hm [C] ?_ ?_
  · simpa only [List.all_cons,List.all_nil,Bool.and_true,check] using
      (Bool.and_eq_true_iff.mpr ⟨hg,ht⟩)
  · rw [← hw, ← hv, weigh, zip_sum, List.map_singleton, List.sum_singleton]
    rfl

theorem cons_ok {α : Type} {x : α} {xs : List α} {f : α → Bool}
    (hx : f x = true) (hs : xs.all f = true) : (x::xs).all f = true :=
  Bool.and_eq_true_iff.mpr ⟨hx,hs⟩

theorem cons_eq {α : Type} {x : α} {xs : List α} {f : α → ℕ} {v : ℕ} {vs : List ℕ}
    (hx : f x = v) (hs : xs.map f = vs) : (x::xs).map f = v::vs := by
  rw [List.map_cons,hx,hs]

#print axioms single

end Gruppen2048.Binary.Third.Small.Certificate
