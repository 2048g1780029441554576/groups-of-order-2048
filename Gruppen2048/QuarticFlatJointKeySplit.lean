module

public import Gruppen2048.QuarticFlatJointFlagForest
public import Gruppen2048.QuarticFlatJointCatalogs

/-! Separate certificates for the two sets of stable flags. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Gruppen2048.Chain.Forest

def treesSized (m n : ℕ) (ts : Trees) :=
  (ts.all fun t => below m t.2) && (ts.map fun t => Gruppen2048.Chain.Forest.size t.2 + 1).sum == n

theorem checked_keys {d r : ℕ} {gs : List ℕ} {ls : List (List ℕ)}
    {rs : List PlaneMove} {ts : Trees} {n a : ℕ}
    (hm : rs.all (goodPlaneMove d r gs ls) = true)
    (ht : treesSized rs.length n ts = true)
    (hl : (keys d r gs ls).length = n)
    (hx : listMask (keys d r gs ls) = a)
    (hv : treeMask (fun i => moveIndex d rs[i]!) ts = a) :
    keyCheck d r gs ls rs ts = true := by
  rw [treesSized,Bool.and_eq_true,beq_iff_eq] at ht
  rw [keyCheck,Bool.and_eq_true,Gruppen2048.Chain.Forest.check,
    Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
  exact ⟨hm,ht.1,ht.2.trans hl.symm,hv.trans hx.symm⟩

theorem checked_step {α} {p : α → Bool} {x : α} {xs : List α}
    (hx : p x = true) (hs : xs.all p = true) : (x :: xs).all p = true := by
  rw [List.all_cons,hx,hs]; rfl

set_option Elab.async false in
#print axioms checked_keys

end Gruppen2048.Binary.Fourth.Flat.Joint
