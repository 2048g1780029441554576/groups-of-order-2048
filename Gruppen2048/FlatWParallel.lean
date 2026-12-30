module
public import Gruppen2048.FlatWList
public import Gruppen2048.FlatWCompare

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Forest.Simd
open Steps Planes
abbrev Paint := ℕ → ℕ
def owner (c : Paint) (i : ℕ) := c i % 32768
def ink (c : Paint) (i : ℕ) : Plane :=
  ⟨cut (c i) 15 64,cut (c i) 79 64,cut (c i) 143 64,
   cut (c i) 207 64,cut (c i) 271 64,cut (c i) 335 64⟩
def dye (c : Paint) (i : ℕ) (q : Form) := (get (ink c i) q).val
def shade (c : Paint) (i : ℕ) (q : Form) := (owner c i,dye c i q)
noncomputable def color (c : Paint) (u : Param) :=
  shade c (checked.slot.symm u.1).val u.2

theorem color_at (c : Paint) (i : ℕ) (hi : i < count) (q : Form) :
    color c (data.pt i,q) = shade c i q := by
  let j : Fin count := ⟨i,hi⟩
  change shade c (checked.slot.symm (checked.slot j)).val q = _
  rw [Equiv.symm_apply_apply]

def leaf (c : Paint) (i : ℕ) :=
  data.root i → owner c i = i ∧ ∀ q : Form, data.dist i q.val = 0 → dye c i q = q.val
instance (c : Paint) (i : ℕ) : Decidable (leaf c i) := by unfold leaf;infer_instance

theorem on_leaf {c : Paint} (h : ∀ i, i < count → leaf c i) (r : data.Leaves) :
    color c (data.param r) = (r.1.val,r.2.val.val) := by
  obtain ⟨a,b⟩ := h r.1.val r.1.isLt r.2.property.1
  rw [Tables.param,color_at c _ r.1.isLt,shade,a,b _ r.2.property.2]

theorem color_inj {c : Paint} (h : ∀ i, i < count → leaf c i) :
    Function.Injective (color c ∘ data.param) := by
  rintro ⟨i,q⟩ ⟨j,r⟩ he
  rw [Function.comp_apply,Function.comp_apply,on_leaf h,on_leaf h] at he
  have hh : i = j := Fin.ext (congrArg Prod.fst he)
  subst j
  have hk : q = r := Subtype.ext (Fin.ext (congrArg Prod.snd he))
  rw [hk]

def arrowAt (packet n : ℕ) := cut packet (120*n) 120

def agreesAt (c : Paint) (i k : ℕ) (u : Plane) :=
  owner c i = owner c k ∧ matchesAll u (ink c i) (ink c k)
instance (c : Paint) (i k : ℕ) (u : Plane) : Decidable (agreesAt c i k u) := by
  unfold agreesAt;infer_instance

def verifies (c : Paint) (i x : ℕ) (w : Wish) :=
  parent x < count ∧ w.test (witness x) ∧ data.good i x ∧
  agreesAt c i (parent x) (data.trans x unit)
instance (c : Paint) (i x : ℕ) (w : Wish) : Decidable (verifies c i x w) := by
  unfold verifies;infer_instance

theorem verifies.can {c : Paint} {i x : ℕ} {w : Wish} (h : verifies c i x w) (hi : i < count)
    (q : Form) : Can (color c) (data.pt i,q) w := by
  obtain ⟨hk,hw,hg,he,ha⟩ := h
  obtain ⟨e,he'⟩ := Steps.fast hg q
  refine ⟨_,e,witness x,he',?_,hw⟩
  have hv := congrArg Fin.val (ha.get_eq q)
  rw [Tables.trans,get_move,get_unit] at hv
  rw [color_at _ _ hk,color_at _ _ hi,shade,shade,he]
  exact Prod.ext rfl hv

def audit (c : Paint) (i packet : ℕ) :=
  leaf c i ∧ Checklist (data.pt i).s (fun j => verifies c i (arrowAt packet j))
instance (c : Paint) (i packet : ℕ) : Decidable (audit c i packet) := by unfold audit;infer_instance

def Tested (c : Paint) (i : ℕ) := ∃ packet, audit c i packet

theorem exact_of_tested {c : Paint} (h : ∀ i, i < count → Tested c i) :
    profileCount [4,3,1,1,1,1] = 52719 := by
  have hl : ∀ i, i < count → leaf c i := fun i hi => (h i hi).elim (fun _ hp => hp.1)
  have he : Elementary (color c) := by
    apply elementary_of_list
    rintro ⟨p,q⟩
    obtain ⟨i,rfl⟩ := checked.slot.surjective p
    obtain ⟨_,hp⟩ := h i.val i.isLt
    exact hp.2.map (D:=fun _ => Can (color c) (data.pt i.val,q))
      (fun _ _ hw => hw.can i.isLt q)
  exact checked.exact_count (color c) (color_inj hl) he.holdB he.holdZH

#print axioms exact_of_tested
variable {c : Paint}

def Block (c : Paint) (lo len : ℕ) := ∀ i, lo ≤ i → i < lo+len → Tested c i

theorem single {i : ℕ} (h : Tested c i) : Block c i 1 := by
  intro j hj hk
  rwa [show j = i by omega]

theorem Block.join {lo n m : ℕ} (a : Block c lo n) (b : Block c (lo+n) m) : Block c lo (n+m) := by
  intro i hi hu
  by_cases hx : i < lo+n
  · exact a i hi hx
  exact b i (by omega) (by omega)

theorem Block.complete (h : Block c 0 count) : profileCount [4,3,1,1,1,1] = 52719 :=
  exact_of_tested (c:=c) fun i hi => h i (Nat.zero_le _) (by omega)

#print axioms Block.complete
end Forest.Simd
end Gruppen2048.Flat.V
