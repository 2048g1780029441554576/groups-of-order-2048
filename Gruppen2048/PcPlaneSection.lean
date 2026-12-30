module

public import Gruppen2048.PcFastJoin
public import Gruppen2048.PcMaskedPlanes

/-! Die Vollständigkeit der Ebenenliste in kurzen Abschnitten prüfen. -/

@[expose] public section

namespace Gruppen2048.PC

def planeRow (vs : List ℕ) (m a : ℕ) : List (List ℕ) :=
  (vs.filter fun b =>
    decide (a < b) && decide (b < (a ^^^ b)) && masked m (a ^^^ b)).map
      (fun b => [a,b])

variable {z : BasisTree} {as : Mark.LineTable} {vs cs xs ys : List ℕ}
    {m : ℕ} {rs ss : List PlaneRoute}

def PlaneSection (z : BasisTree) (as : Mark.LineTable) (vs : List ℕ) (m : ℕ)
    (xs : List ℕ) (rs : List PlaneRoute) : Prop :=
  RouteSection z as rs (xs.flatMap (planeRow vs m))

theorem PlaneSection.join (hr : PlaneSection z as vs m xs rs)
    (hs : PlaneSection z as vs m ys ss) :
    PlaneSection z as vs m (xs ++ ys) (rs ++ ss) := by
  unfold PlaneSection
  rw [List.flatMap_append]
  exact RouteSection.append hr hs

theorem PlaneSection.result (h : PlaneSection z as vs m xs rs)
    (he : xs = vs) (hv : spansCheck cs vs m = true) :
    RouteSection z as rs (planeBases vs) := by
  subst xs
  rw [← maskedPlanes_eq hv]
  exact h

end Gruppen2048.PC
