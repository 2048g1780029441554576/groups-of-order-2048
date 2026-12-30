module

public import Gruppen2048.LayerRootPacket

/-! A single orbit only needs a list of changes reaching enough images. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Pairing Third.Wide Third.Support Orb

variable {d e h k n b : ℕ} {s : Family d e} {cs : List (List ℕ)} {M : List PQ}
  {l : Rays} {m : Masks e d} {ts : Fin n → Sample} {q : Vec d → Vec e}

noncomputable def solo (cr : Table2 (crossMap s) cs) (hm : m.Valid ts q)
    (hq : ∀ v, quad s v = q v) (x : Item) (hk : x.dim ≤ k)
    (hx : x.check n h k cs M m l = true) : Segment s h k :=
  pieceWith cr hm hq x (fun h => False.elim (Nat.not_lt_of_le hk h)) hx

theorem solo_block (cr : Table2 (crossMap s) cs) (hm : m.Valid ts q)
    (hq : ∀ v, quad s v = q v) (x : Item) (hk : x.dim ≤ k)
    (hx : x.check n h k cs M m l = true)
    (hd : Module.finrank F (solveSpace s) ≤ b)
    (hg : M.all (good d e cs) = true) (hw : grass b h ≤ (tags h M l x.w).length) :
    Block (solo cr hm hq x hk hx).a s := by
  have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp hx).1).1).1
  have hv (y) (hy : y ∈ M) := change_ok cr (List.all_eq_true.mp hg y hy)
  have hp : Packet s l (fun _ => 0) 0 1 (tags h M l x.w).length (solo cr hm hq x hk hx).a :=
    Packet.atom hv (A := x.w.dat cr hh) rfl (x.w.dat_fits cr hh) (solo cr hm hq x hk hx).checked rfl
  exact hp.block hd hw

#print axioms solo_block

end Gruppen2048.Binary.Fourth.Layer.Root
