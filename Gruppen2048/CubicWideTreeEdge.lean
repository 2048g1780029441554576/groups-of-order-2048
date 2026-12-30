module

public import Gruppen2048.CubicWideTreeSplit

/-! Edges of the image recursion carry a two-sided change of basis.
The index selects a previously verified representative. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Moment.Tree

variable {d m h e sg n : ℕ}

structure Entry where
  ws : List ℕ
  counts : List ℕ

structure Edge where
  x : ℕ
  index : ℕ
  zs : List ℕ
  cs : List ℕ

inductive Bank where
  | point (entry : Entry) (ks : List ℕ) (edges : List Edge)
  | join (size : ℕ) (left right : Bank)

def Bank.read : Bank → ℕ → Entry
  | .point a _ _, _ => a
  | .join k l r, i => if i < k then l.read i else r.read (i-k)

def Valid (d h e sg n : ℕ) (a : Entry) : Prop :=
  ∀ j ≤ n, a.counts[j]! = grow d (squareOf h e sg) j (space h e a.ws)

def Verified (d h e sg n : ℕ) (b : Bank) : Prop :=
  ∀ i, Valid d h e sg n (b.read i)

theorem Verified.join {l r : Bank} (k : ℕ)
    (hl : Verified d h e sg n l) (hr : Verified d h e sg n r) :
    Verified d h e sg n (.join k l r) := by
  intro i
  rw [Bank.read]
  split
  · exact hl _
  · exact hr _

def sameSpan (n : ℕ) (u v : List ℕ) : Bool :=
  let r := bitRank (u ++ v)
  (u ++ v).all (fun w => Nat.blt w (2^n)) && Nat.beq (bitRank u) r && Nat.beq (bitRank v) r

theorem sameSpan_eq {u v : List ℕ} (hm : sameSpan (h*e) u v = true) :
    space h e u = space h e v := by
  simp only [sameSpan,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true,Nat.blt_eq] at hm
  obtain ⟨⟨hb,hu⟩,hv⟩ := hm
  have ha := space_rank (h := h) (e := e) hb
  rw [space_append] at ha
  have hl := space_rank (h := h) (e := e) (ws := u) fun x hx =>
    hb x (List.mem_append_left v hx)
  have hr := space_rank (h := h) (e := e) (ws := v) fun x hx =>
    hb x (List.mem_append_right u hx)
  exact (Submodule.eq_of_le_of_finrank_eq le_sup_left (hl.trans (hu.trans ha.symm))).trans
    (Submodule.eq_of_le_of_finrank_eq le_sup_right (hr.trans (hv.trans ha.symm))).symm

def edgeOk (h e sg : ℕ) (next : Bank) (ws : List ℕ) (a : Edge) : Bool :=
  let f := applyBits (cols h e a.zs a.cs)
  decide (GoodMatrix h a.zs) && decide (GoodMatrix e a.cs) && Nat.beq (f sg) sg &&
    sameSpan (h*e) (a.x::ws) ((next.read a.index).ws.map f)

theorem edge_sound {next : Bank} {ws : List ℕ} {a : Edge}
    (hv : Verified d h e sg n next) (ha : edgeOk h e sg next ws a = true) {j : ℕ} (hj : j ≤ n) :
    (next.read a.index).counts[j]! =
      grow d (squareOf h e sg) j (space h e (a.x::ws)) := by
  simp only [edgeOk,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq] at ha
  obtain ⟨⟨⟨hz,hc⟩,hs⟩,hm⟩ := ha
  obtain ⟨Z,hZ⟩ := exists_basis hz
  obtain ⟨C,hC⟩ := exists_basis hc
  have ht := (transform hZ hC sg).symm.trans (congrArg (squareOf h e) hs)
  rw [hv a.index j hj,sameSpan_eq (h := h) (e := e) hm,space_transform hZ hC,
    grow_move _ _ Z C ht]

#print axioms edge_sound

end Gruppen2048.Binary.Third.Moment.Tree
