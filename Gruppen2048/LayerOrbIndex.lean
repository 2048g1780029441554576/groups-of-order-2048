module

public import Gruppen2048.LayerOrbBound
public import Gruppen2048.LayerOrbWords

/-! Ein Stabilisatorbeweis pro Rahmen. Geprüft werden ausschließlich
die Erzeuger sowie je ein Index auf den beiden Stufen. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Pairing Third.Wide Third.Support Root

variable {d e h k b : ℕ} {A : Datum d e h} {r : Next A k} {u w : Wire}
    {M N : List PQ} {cs : List (List ℕ)}

abbrev LiftCols := Mat × Mat × Mat × Mat

def accepted (d e h k : ℕ) (cs : List (List ℕ)) (u w : Wire) (x : LiftCols) :=
  Root.good d e cs (x.1,x.2.1) &&
    Root.accepts d e h u (x.1,x.2.1) (x.1,x.2.2.1) &&
    Root.accepts d h k w (x.1,x.2.2.1) (x.1,x.2.2.2)

theorem accepted_mem (cr : Table2 (crossMap A.s) cs) (hu : u.Fits A.S A.B)
    (hw : w.Fits r.T r.C) {x : LiftCols} (hx : accepted d e h k cs u w x = true) :
    IsMember (stab ⟨A,r⟩) x.1 := by
  obtain ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨hc,hl⟩ := Bool.and_eq_true_iff.mp hx
  have ha := lift_ok hu (change_ok cr hc) hl
  have hp : Encodes (pick d x.1) x.1 := ha.p
  have hz : Encodes (pick h x.2.2.1) x.2.2.1 := ha.z
  obtain ⟨Q,hQ⟩ := ha.admits
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Nat.beq_eq] at ht
  obtain ⟨U,hU⟩ := exists_basis ht.1.2
  have hm : (high ⟨A,r⟩).Maps (high ⟨A,r⟩) (pick d x.1).toLinearMap
      (pick h x.2.2.1).toLinearMap U.toLinearMap := by
    apply (Ops.maps_iff ..).mpr
    constructor
    · intro j
      have hh := congrArg (unpack k) (ht.2 j.val j.isLt).1
      rw [hU.apply,← hw.sq.eq j,hw.sq.apply,← hz.2.2 j] at hh
      exact fun i => congrFun hh i
    · intro i j
      have hh := congrArg (unpack k) ((ht.2 j.val j.isLt).2 i.val i.isLt)
      rw [hU.apply,← hw.act.eq i j,hw.act.apply,← hp.2.2 i,← hz.2.2 j] at hh
      exact fun a => congrFun hh a
  exact ⟨⟨Q,_,mult U,hQ,fun z => congrArg Multiplicative.ofAdd (hm.1 z),
    fun y z => congrArg Multiplicative.ofAdd (hm.2 y z)⟩,hp⟩

structure Ticket (d : ℕ) where
  lib : Library d
  moves : List LiftCols

def Ticket.check (x : Ticket d) (e h k bound count : ℕ) (cs : List (List ℕ))
    (u w : Wire) (N : List PQ) (l : Rays) :=
  Nat.ble bound (x.lib.size * (tags k N l w).length * count) &&
    decide (x.moves.map Prod.fst = x.lib.gens) && x.moves.all (accepted d e h k cs u w)

theorem Ticket.valid (x : Ticket d) (cr : Table2 (crossMap A.s) cs)
    (hu : u.Fits A.S A.B) (hw : w.Fits r.T r.C)
    (hv : ∀ t ∈ M, Change A.s t) (hn : ∀ t ∈ N, Lift A t)
    (hb : Nat.card (Third.Wide.parent A.s) ≤ b) {l m : Rays}
    (hx : x.check e h k b (tags h M l u).length cs u w N m = true) :
    ForFrame ⟨A,r⟩ x.lib.lines := by
  simp only [check,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,List.all_eq_true] at hx
  apply x.lib.valid
  · have hh := ((Nat.mul_le_mul_right _ (high_bound hw hn m)).trans
        (low_bound hu hv l)).trans (hb.trans hx.1.1)
    have hpos := (Nat.card_pos (α := Third.Wide.parent A.s)).trans_le (hb.trans hx.1.1)
    rw [Nat.mul_assoc] at hpos
    rw [Nat.mul_assoc,Nat.mul_assoc] at hh
    exact Nat.le_of_mul_le_mul_right hh (Nat.pos_of_mul_pos_left hpos)
  · rw [← hx.1.2]
    intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    exact accepted_mem cr hu hw (hx.2 z hz)

#print axioms accepted_mem
#print axioms Ticket.valid

end Gruppen2048.Binary.Fourth.Layer.Orb
