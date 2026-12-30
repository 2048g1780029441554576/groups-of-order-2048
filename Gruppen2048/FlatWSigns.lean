module
public import Gruppen2048.FlatWInnerZ
public import Gruppen2048.FlatWFree

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
namespace Steps
variable {i : Index} {t : Triple i.N}

def sign (x : Addr i) : Bool :=
  let v := act x i.t * i.t⁻¹
  v.flag || decide (dep v.low < 4)

theorem sign_off (x : Addr i) :
    sign x = false ↔ act x i.t * i.t⁻¹ ∈ i.floor 4 := by
  suffices ∀ v : i.N, (v.flag || decide (dep v.low < 4)) = false ↔ v ∈ i.floor 4
    from this _
  rintro ⟨k,b⟩
  cases b
  · rw [show (Step.M.mk k false : i.N) = i.step.inc k from rfl, Index.floor_mem (by decide)]
    change (false || decide (dep k < 4)) = false ↔ _
    simp
  constructor
  · simp
  rintro ⟨a,_,he⟩
  exact (Bool.false_ne_true (congrArg Step.M.flag he)).elim

theorem signs (h : Valid t) (hi : Active i) (p : Frame t.M 6)
    (hb : p.w = t.inc i.b) (hz : p.z = t.inc i.Z)
    {x : t.M} {s : Step i.N} (hx : Stamp t.inc x s) {d : Addr i} (hd : s.α = act d) :
    p.toAxes.A x = 0 ∧ p.toAxes.C x = fi (sign d) := by
  have hw : ⁅x,p.w⁆ ∈ series t.M 3 := by
    rw [hb,hx.bracket,hd,h.level 3 (by decide) (by decide)]
    exact ⟨_,(act_normal hi d).2.wb,rfl⟩
  have hc : p.r = t.inc i.t := by
    rw [Frame.r,hb,hz,← map_commutatorElement,Index.b,Index.Z,← map_commutatorElement,← r_eq]
    rfl
  constructor
  · have hh := p.toAxes.action p.hw x
    rw [bit_swap,bit_zero.mpr hw,p.aw,p.bw,zero_mul,zero_add,one_mul] at hh
    exact hh.symm
  have hh := p.l₂.br p.l₃ p.ht p.nt p.hr x
  rw [bit_one.mpr p.nr,one_mul,bit_swap 3 p.r x,hc,hx.bracket,hd] at hh
  rw [Axes.C,← hh]
  have hm : t.inc (act d i.t * i.t⁻¹) ∈ series t.M 4 ↔ sign d = false :=
    (image_mem t.inj (h.level _ (by decide) (by decide)).symm).trans (sign_off d).symm
  cases e : sign d
  · exact bit_zero.mpr (hm.mpr e)
  exact bit_one.mpr (fun k => Bool.false_ne_true ((hm.mp k).symm.trans e))

def allowed (s : Site) (l m n : Bool) :=
  ((l && sign s.x) ^^ (m && sign s.y) ^^ (n && sign s.z)) = false

instance (s : Site) (l m n : Bool) : Decidable (allowed s l m n) := by
  unfold allowed;infer_instance

noncomputable def tail (u : Param) (l m n : Bool) :=
  tailWord (triple u).X (triple u).Y (triple u).Z l m n

theorem flags_tail (u : Param) (p : Frame (GroupOf u) 6)
    (hb : p.w = baseB u) (hz : p.z = baseZ u) (l m n : Bool) :
    p.toAxes.A (tail u l m n) = 0 ∧
    (p.toAxes.C (tail u l m n) = 0 ↔ allowed u.1.s l m n) := by
  obtain ⟨e,g,k⟩ := u.1.fitsSite u.2
  obtain ⟨a,d⟩ := signs (good u) u.1.s.hi p hb hz (triple u).own.one e
  obtain ⟨b,f⟩ := signs (good u) u.1.s.hi p hb hz (triple u).own.two g
  obtain ⟨c,j⟩ := signs (good u) u.1.s.hi p hb hz (triple u).own.three k
  have a₀ : p.toAxes.A 1 = 0 := by rw [Axes.A,commutatorElement_one_right,bit_identity]
  have c₀ : p.toAxes.C 1 = 0 := by rw [Axes.C,commutatorElement_one_right,bit_identity]
  simp only [tail,tailWord,Axes.A_mul,Axes.C_mul,apply_ite p.toAxes.A,apply_ite p.toAxes.C,
    a,b,c,d,f,j,a₀,c₀,ite_self,add_zero,true_and,allowed]
  exact (by decide +kernel : ∀ l m n x y z : Bool,
    ((if l then fi x else 0)+(if m then fi y else 0)+(if n then fi z else 0) = 0 ↔
      ((l && x) ^^ (m && y) ^^ (n && z)) = false)) l m n _ _ _

end Steps
end Gruppen2048.Flat.V
