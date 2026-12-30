module

public import Gruppen2048.LayerRootRowSwitchCharge
public import Gruppen2048.LayerSwitchRooms

/-! Every selected tensor orbit occurs in the old frame catalogue. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Space.Index

open Third Third.Pairing Third.Wide Switch

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1600000

variable {h : ℕ} {A : Datum 3 4 h} {ws : List ℕ} {gs : List Root.PQ}
  {xs : List Row} (b : Index A ws gs xs)

theorem inhabited_room (hh : 3 ≤ h) (i : Fin xs.length) :
    Nonempty (Rooms (b.mark i) 3) := by
  let m := b.mark i
  let w := 3 - Module.finrank F m.val.core
  have he : w + Module.finrank F m.val.core = 3 := Nat.sub_add_cancel (b.small i)
  have hw : w ≤ Module.finrank F (Rooms.W m) := by
    have hu := m.val.core.finrank_quotient_add_finrank.trans b.dim
    exact Nat.le_of_add_le_add_right (he.trans_le (hh.trans_eq hu.symm))
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank hw
  refine ⟨(Rooms.lower m he).symm ⟨Submodule.span F (Set.range f),?_⟩⟩
  exact (Rooms.range_dim _).mpr ((finrank_span_eq_card hf).trans (Fintype.card_fin _))

def Assigned (u : Book) : Prop :=
  ∃ j : Fin u.n → Fin xs.length, Catalog u.frames b.mark j ∧ Function.Surjective j ∧
    (∀ i, ∃! k, ∃ U : Rooms (b.mark k) 3, key ((b.mark k).frame U) = key (u.frames i)) ∧
    (∀ k, (b.mark k).value 3 = ∑ i : {i // j i = k}, Tall.fee (u.frames i.val))

theorem assigned (u : Book) (hh : 3 ≤ h) (ha : Exhausts gs A.s)
    (hs : A.s = RootBase4.s u.index) : b.Assigned u := by
  have hb : Root.Block u.frames A.s := by rw [hs]; exact u.block
  obtain ⟨j,hj⟩ := b.catalog hb ha.all
  refine ⟨j,hj,?_,?_,?_⟩
  · intro k
    obtain ⟨U⟩ := b.inhabited_room hh k
    obtain ⟨i,_⟩ := hj.locate k U
    exact ⟨i.val,i.property⟩
  · intro i
    refine ⟨j i,hj.assign i,?_⟩
    rintro k ⟨U,hU⟩
    exact (hj.belongs k i U hU).symm
  · intro k
    refine (hj.mark_sum k).trans (Finset.sum_congr ?_ fun _ _ => rfl)
    ext
    simp

#print axioms inhabited_room
#print axioms assigned

end Space.Index

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
