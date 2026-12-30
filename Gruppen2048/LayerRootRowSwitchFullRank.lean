module

public import Gruppen2048.LayerRootRowSwitchBalance

/-! A rank-three tensor has only one admissible room. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Space

open Third Third.Pairing Third.Wide Switch
open scoped Classical

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1200000

def fromFrame (a : Frame 3 4 3 1) : Switch.Mark a.1.s :=
  ⟨Tensor.ofNext a.1 a.2,Tensor.ofNext_good _ _⟩

theorem ownRoom (a : Frame 3 4 3 1) :
    ∃ U : Rooms (fromFrame a) 3, Link ((fromFrame a).frame U) a 1 := by
  obtain ⟨⟨m,U⟩,hl⟩ := Flags.above (s := a.1.s) (P := 1) (Q := 1) a (fun _ => rfl)
  have he : m = fromFrame a := by
    apply Subtype.ext
    have hu := Flags.based_eq (⟨m,U⟩ : Flags a.1.s 3)
    obtain ⟨Q,Z,V',hp,ht,hc⟩ := hl
    have hq : Q = 1 := middle_match_unique _ _ _ _ _ hp.quad_eq (fun _ => rfl)
    subst Q
    have hm := (Tensor.pull_iff hp (Flags.based (⟨m,U⟩ : Flags a.1.s 3)).2 a.2).mpr
      ⟨fun z => Multiplicative.ofAdd.injective ((top_id _ _).symm.trans (ht z)),
       fun x z => Multiplicative.ofAdd.injective ((top_id _ _).symm.trans (hc x z))⟩
    exact hu.symm.trans hm.symm
  subst m
  exact ⟨U,hl⟩

theorem core_max (a : Frame 3 4 3 1) (hi : Function.Injective a.2.C) :
    Module.finrank F (fromFrame a).val.core = 3 := by
  have hh : Function.Injective (fromFrame a).val.c := (Tensor.row_injective a.1).comp hi
  refine le_antisymm ?_ ?_
  · have he := ((Tensor.occurs a.1 (fromFrame a).val).mp ⟨a.2,rfl⟩).2
    exact (Submodule.finrank_mono he).trans_eq (Tensor.row_rank _)
  · have he : LinearMap.range (fromFrame a).val.c ≤ (fromFrame a).val.core := le_sup_right
    have h := Submodule.finrank_mono he
    rwa [LinearMap.finrank_range_of_inj hh,Module.finrank_fin_fun] at h

theorem fullRoom {s : Family 3 4} (m : Switch.Mark s)
    (hr : Module.finrank F m.val.core = 3) : Subsingleton (Rooms m 3) := by
  have he (U : Rooms m 3) : m.val.core = U.val.val :=
    Submodule.eq_of_le_of_finrank_eq U.property (hr.trans U.val.property.symm)
  exact ⟨fun U V' => Subtype.ext (Subtype.ext ((he U).symm.trans (he V')))⟩

theorem solo (a : Frame 3 4 3 1) (hr : Module.finrank F (fromFrame a).val.core = 3) :
    (fromFrame a).value 3 = Tall.fee a ∧
    Nat.card (Switch.Mark.H (fromFrame a)) = Nat.card (stab a) := by
  let m := fromFrame a
  obtain ⟨U,hU⟩ := ownRoom a
  have hroom := fullRoom m hr
  let := Fintype.ofFinite (Switch.Mark.H m)
  let := Fintype.ofFinite (Rooms m 3)
  have hu : ∀ W : Rooms m 3, key (m.frame W) = key a := fun W =>
    key_eq.mpr ⟨1,by rw [Subsingleton.elim W U]; exact hU⟩
  have hk (W V' : Rooms m 3) : (() : Unit) = () ↔ key (m.frame W) = key (m.frame V') :=
    iff_of_true rfl ((hu W).trans (hu V').symm)
  constructor
  · have h := m.balance (fun _ : Rooms m 3 => ()) hk (fun _ => ⟨U,rfl⟩) (fun _ => Tall.fee a)
      (fun W => same_fee (hu W))
    simp only [Fintype.sum_unique] at h
    exact m.value_eq h
  · have he (P : First 3) : Switch.Mark.carries m m P ↔ Link a a P := by
      constructor
      · intro hp
        obtain ⟨W,hw,_⟩ := Switch.Mark.pullback hp U
        rw [Subsingleton.elim W U] at hw
        simpa using (hU.symm.trans hw).trans hU
      · intro hp
        apply Switch.Mark.of_link (U := U) (V' := U)
        simpa using (hU.trans hp).trans hU.symm
    exact Nat.card_congr (Equiv.subtypeEquivRight he)

#print axioms ownRoom
#print axioms core_max
#print axioms solo

end Space

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
