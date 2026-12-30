module

public import Gruppen2048.LayerSeedCircuit

/-! Unabhängige Koordinaten dreier Wörter für die Faktorengleichung. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.ANF

variable {d e n : ℕ}

def input (f : Fin (d+e) → Fin n) : Word d e :=
  (fun i => atom (f (Fin.natAdd d i)).val, fun i => atom (f (Fin.castAdd e i)).val)

def arg1 (d e : ℕ) := input (d:=d) (e:=e) (Fin.castAdd ((d+e)+(d+e)))
def arg2 (d e : ℕ) := input (d:=d) (e:=e) (fun i => Fin.natAdd (d+e) (Fin.castAdd (d+e) i))
def arg3 (d e : ℕ) := input (d:=d) (e:=e) (fun i => Fin.natAdd (d+e) (Fin.natAdd (d+e) i))

def empty (d e : ℕ) : Word d e := (zero e,zero d)
def pureW (p : Word d e) : Word d e := (p.1,zero d)

theorem input_eq {s : Family d e} (x : Vec n) (f : Fin (d+e) → Fin n)
    (u : Twist s) (h : ∀ i, x (f i) = Fin.append u.2 u.1 i) :
    word s x (input f) = u := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact (ev_atom x (f (Fin.natAdd d i))).trans ((h _).trans (Fin.append_right _ _ _))
  · exact (ev_atom x (f (Fin.castAdd e i))).trans ((h _).trans (Fin.append_left _ _ _))

theorem inputs {s : Family d e} (x y z : Twist s) :
    ∃ v : Vec ((d+e)+((d+e)+(d+e))), word s v (arg1 d e) = x ∧
        word s v (arg2 d e) = y ∧ word s v (arg3 d e) = z := by
  let f (u : Twist s) : Vec (d+e) := Fin.append u.2 u.1
  let v : Vec ((d+e)+((d+e)+(d+e))) := Fin.append (f x) (Fin.append (f y) (f z))
  refine ⟨v,input_eq v _ _ (fun i => Fin.append_left _ _ _),?_,?_⟩
  · apply input_eq
    intro i
    exact (Fin.append_right (f x) (Fin.append (f y) (f z)) _).trans (Fin.append_left _ _ _)
  · apply input_eq
    intro i
    exact (Fin.append_right (f x) (Fin.append (f y) (f z)) _).trans (Fin.append_right _ _ _)

end Gruppen2048.Binary.Fourth.Layer.ANF
