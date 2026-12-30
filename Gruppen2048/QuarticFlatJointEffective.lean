module

public import Gruppen2048.QuarticFlatJointPacked

/-! Bit columns for the support of the radical marks and the joint rank. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

def forMark (d : ℕ) (ps : Places) (u : ℕ) :=
  if u.testBit d then supportWords d ps (u % 2^d) else Incidence.columns d ps (u % 2^d)

def forSupport (d m : ℕ) (ps : Places) (gs : List ℕ) (c : ℕ) (us : List ℕ) :=
  stepWords m ps gs ++ (Incidence.columns d ps c ++ us.flatMap (forMark d ps))

def effectiveRank (d m : ℕ) (ps : Places) (gs : List ℕ) (c : ℕ) (js as us bs : List ℕ) (x : ℕ) :=
  packedRank d m ps (coeffWords ps gs) as us (js.map (productWord ps c))
    (forSupport d m ps gs c us) c bs x

def reducedExponent (d m : ℕ) (ps : Places) (gs : List ℕ) (c : ℕ) (js as us bs : List ℕ) (x : ℕ) :=
  m*(as.length+2) + js.length*(bs.length+1) - effectiveRank d m ps gs c js as us bs x

end Gruppen2048.Binary.Fourth.Flat.Joint
