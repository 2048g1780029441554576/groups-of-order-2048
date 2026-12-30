module
public import Gruppen2048.FlatWUpper
public import Gruppen2048.FlatWOuterZ

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open Planes
namespace Forest.Tables
variable {d : Tables}

def next (d : Tables) (i : ℕ) (q : Form) :=
  let x := d.step i q.val
  get (d.side (cut x 3 13) (!(x.testBit 22))) (form (x >>> 16))

def terminal (d : Tables) (i : ℕ) (q : Form) : ℕ → Form
  | 0 => q
  | n+1 => if d.dist i q.val = 0 then q else terminal d i (d.next i q) n

def code (d : Tables) (i : ℕ) (q : Form) : ℕ × Form :=
  let j := d.land i 7
  (j,d.terminal j (get (d.act i unit 7) q) 5)

theorem code_leaf (r : d.Leaves) : d.code r.1.val r.2.val = (r.1.val,r.2.val) := by
  have hr := r.2.property.1
  have ht := r.2.property.2
  unfold code
  rw [land,ite_eq_left hr,act,ite_eq_left hr,get_unit]
  change (_,d.terminal r.1.val r.2.val 5) = _
  rw [terminal,ite_eq_left ht]

namespace Verified
variable (h : d.Verified)

noncomputable def slot : Fin count ≃ Point :=
  Equiv.ofBijective _ (ForestOK.listing (d:=d) h.tree.all.1)

noncomputable def indexOf (u : Param) := d.code (h.slot.symm u.1).val u.2

theorem at_slot (i : Fin count) (q : Form) :
    h.indexOf (d.pt i.val,q) = d.code i.val q := by
  change d.code (h.slot.symm (h.slot i)).val q = _
  rw [Equiv.symm_apply_apply]

theorem index_inj : Function.Injective (h.indexOf ∘ d.param) := by
  rintro ⟨i,q⟩ ⟨j,r⟩ he
  change h.indexOf (d.pt i.val,q.val) = h.indexOf (d.pt j.val,r.val) at he
  rw [h.at_slot,h.at_slot,code_leaf (d:=d) ⟨i,q⟩,code_leaf (d:=d) ⟨j,r⟩] at he
  have hij : i = j := Fin.ext (congrArg Prod.fst he)
  subst j
  have hr : q = r := Subtype.ext (congrArg Prod.snd he)
  rw [hr]

theorem by_steps (b : Steps.BMoves h.indexOf) (z : Steps.ZMoves h.indexOf)
    (g : Steps.Outer h.indexOf) (s : Steps.Same h.indexOf) :
    profileCount [4,3,1,1,1,1] = 52719 :=
  h.exact_count h.indexOf h.index_inj (g.hold z s) (b.hold s)

end Verified
end Forest.Tables

namespace Forest
noncomputable def classIndex := checked.indexOf

theorem by_steps (b : Steps.BMoves classIndex) (z : Steps.ZMoves classIndex)
    (g : Steps.Outer classIndex) (s : Steps.Same classIndex) :
    profileCount [4,3,1,1,1,1] = 52719 :=
  checked.by_steps b z g s

#print axioms checked
#print axioms Tables.Verified.index_inj
#print axioms by_steps
end Forest
end Gruppen2048.Flat.V
