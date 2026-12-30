module

public import Gruppen2048.LayerRoot3431
public import Gruppen2048.LayerRootRowSwitchPlane

/-! The fifteen verified parents and the interpretation of their frame sums. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

open Third Third.Pairing Third.Wide Third.Support Orb

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def pack (xs : List ℕ) := xs[0]! + 8 * xs[1]! + 64 * xs[2]!

structure Book where
  index : Fin 15
  n : ℕ
  frames : Fin n → Frame 3 4 3 1
  matrices : List Root.PQ
  keys : List ℕ
  block : Root.Block frames (RootBase4.s index)
  moves : Root.Action (RootBase4.s index) matrices
  listed : matrices.map (fun x => pack x.1) = keys
  distinct : keys.Nodup
  bound : (RootBase4.L.get index).stab ≤ matrices.length

namespace Book

variable (b : Book)

noncomputable def act (i : Fin b.matrices.length) : Third.Wide.parent (RootBase4.s b.index) :=
  ⟨pick 3 (b.matrices.get i).1,(middle_match_iff _ _ _).mpr
    ⟨_,(b.moves.valid _ (b.matrices.get_mem i)).quad_eq⟩⟩

theorem full : Function.Bijective b.act := by
  have hi : Function.Injective b.act := by
    intro i j h
    have he : pick 3 (b.matrices.get i).1 = pick 3 (b.matrices.get j).1 := congrArg Subtype.val h
    have hp := (b.moves.valid _ (b.matrices.get_mem i)).p
    rw [he] at hp
    have hx := Root.enc_unique hp (b.moves.valid _ (b.matrices.get_mem j)).p
    have hn := b.distinct
    rw [← b.listed] at hn
    have he' := List.nodup_iff_injective_get.mp hn
      (a₁ := ⟨i.val,by simp⟩)
      (a₂ := ⟨j.val,by simp⟩) (by simpa using congrArg pack hx)
    have hv := congrArg (@Fin.val _) he'
    exact Fin.ext hv
  exact ⟨hi,saturate _ hi (by rw [Nat.card_fin]; exact (RootBase4.result.stab b.index).trans b.bound)⟩

theorem exactOrder : Nat.card (Third.Wide.parent (RootBase4.s b.index)) = b.keys.length := by
  rw [← Nat.card_congr (Equiv.ofBijective b.act b.full),Nat.card_fin,← b.listed,List.length_map]

theorem separated : Separate b.frames := b.block.sep

theorem complete : Over b.frames (RootBase4.s b.index) := b.block.over

end Book

noncomputable def fees {n : ℕ} (a : Fin n → Frame 3 4 3 1) :=
  ∑ i, mass (a i) / Nat.card (stab (a i))

theorem fees_append {m n : ℕ} (a : Fin m → Frame 3 4 3 1) (b : Fin n → Frame 3 4 3 1) :
    fees (Fin.append a b) = fees a + fees b := by
  unfold fees
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

noncomputable def Book.charge (b : Book) := fees b.frames

theorem fees_orbits {n : ℕ} (a : Fin n → Frame 3 4 3 1) :
    fees a = ∑ i, Nat.card (Orbits (a i)) := by
  simp only [fees,orbit_card]

#print axioms Book.full
#print axioms Book.exactOrder
#print axioms Book.complete
#print axioms Book.separated
#print axioms fees_append
#print axioms fees_orbits

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
