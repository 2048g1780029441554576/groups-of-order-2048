module
public import Gruppen2048.FlatVDelta

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

noncomputable section
theorem good (u : Param) : Valid (triple u) := u.1.valid u.2
def shiftBy (u : Param) (q : Bil (GroupOf u)) : Param := (u.1,change6 u.2 q.delta)

theorem shift_iso (u : Param) (q : Bil (GroupOf u)) :
    Nonempty (GroupOf (shiftBy u q) ≃* q.Spin (good u).tip) := by
  let b := change6 u.2 q.delta
  refine q.twist (u.1.valid u.2) (u.1.fitsSite u.2) (u.1.fitsSite b) ?_
  change actual (u.1.model b) = perturb (actual (u.1.model u.2)) _
  rw [Point.fields,Point.fields]
  exact u.1.s.data_change u.1.a u.2 _

theorem transfer {u v : Param} (e : GroupOf u ≃* GroupOf v) (q : Bil (GroupOf v)) :
    label (shiftBy u (q.pull e)) = label (shiftBy v q) := by
  obtain ⟨k⟩ := shift_iso u (q.pull e)
  obtain ⟨l⟩ := shift_iso v q
  exact (label_iff _ _).mpr ⟨(k.trans (q.lift _ _ e
    ((good u).tip_map (good v) e))).trans l.symm⟩
end

#print axioms transfer
end Gruppen2048.Flat.V
