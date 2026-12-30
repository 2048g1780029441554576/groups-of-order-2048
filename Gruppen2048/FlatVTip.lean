module
public import Gruppen2048.FlatVCurl

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index} {p : Triple i.N}

def pen (i : Index) := i.step.inc (elt 16)

theorem pen_data : ∀ l, dep (elt 16 : K l) = 4 ∧ (elt 16 : K l)*(elt 16 : K l) = 1 ∧
    ∀ c, tau c (elt 16 : K l) = elt 16 ∧ ∀ x : K l,
      x * elt 16 = if oddZ x then elt 16 * x * v else elt 16 * x := by decide +kernel

theorem pen_push (k : i.N) : k*pen i = last (pen i*k) (Index.odd k) := by
  have ht : i.step.turn k.flag (elt 16) = elt 16 := by
    unfold Step.turn;split;exact ((pen_data _).2.2 _).1;rfl
  have hc : i.step.carry k.flag false = 1 := by cases k.flag <;> rfl
  have hw : i.step.turn k.flag v = v := by
    unfold Step.turn;split;exact (tau_terms _ _).2.1;rfl
  have hh : k*pen i = Step.M.mk (k.low*elt 16) k.flag := by
    change Step.M.mk (k.low*i.step.turn k.flag (elt 16)*i.step.carry k.flag false) (k.flag ^^ false) = _
    rw [ht,hc,mul_one,Bool.xor_false]
  have hu : pen i*k = Step.M.mk (elt 16*k.low) k.flag := by
    change Step.M.mk (elt 16*k.low*1) (false ^^ k.flag) = _
    rw [mul_one,Bool.false_xor]
  rw [hh,hu,((pen_data _).2.2 false).2,Index.odd,last]
  split
  · change _ = Step.M.mk (elt 16*k.low*i.step.turn k.flag v*i.step.carry k.flag false) (k.flag ^^ false)
    rw [hw,hc,mul_one,Bool.xor_false]
  rfl

namespace Valid
variable (h : Valid p)
include h

theorem tip_mem : p.inc i.W ∈ series p.M 5 ∧ p.inc i.W ≠ 1 := by
  obtain ⟨f,_,_,hb,_⟩ := h.scene
  rw [Index.W,← last_bit,map_pow,map_pow]
  change p.inc i.b^4 ∈ _ ∧ p.inc i.b^4 ≠ 1
  rw [← hb]
  exact w4 f

theorem tip_unique {x : p.M} (hx : x ∈ series p.M 5) (nx : x ≠ 1) : x = p.inc i.W := by
  obtain ⟨f,_⟩ := h.scene
  obtain ⟨k,hk⟩ := f.top_power h.tip_mem.1 h.tip_mem.2 hx
  fin_cases k
  · exact (nx (hk.trans (pow_zero _))).elim
  exact hk.trans (pow_one _)

theorem tip_central (x : p.M) : p.inc i.W*x = x*p.inc i.W := by
  obtain ⟨f,_⟩ := h.scene
  have he := br_mem h.tip_mem.1 x
  rw [f.stop,Subgroup.mem_bot] at he
  exact (commutatorElement_eq_one_iff_commute.mp he).eq

def tip (h : Valid p) : Tip p.M where
  w := p.inc i.W
  mem := series_antitone (by decide : 1 ≤ 5) h.tip_mem.1
  sq := by rw [← map_mul,Index.W,← map_mul,(v_prop _).2,map_one,map_one]
  central := h.tip_central

theorem tip_map {j : Index} {u : Triple j.N} (g : Valid u) (e : p.M ≃* u.M) :
    e h.tip.w = g.tip.w :=
  g.tip_unique ((mem_e e _ _).mpr h.tip_mem.1) (fun he => h.tip_mem.2 (e.injective (he.trans (map_one e).symm)))

theorem pen_mem : p.inc (pen i) ∈ series p.M 4 :=
  (h.mem (by decide) (by decide)).mpr (pen_data _).1.ge

theorem pen_sq : p.inc (pen i)*p.inc (pen i) = 1 := by
  rw [← map_mul,pen,← map_mul,(pen_data _).2.1,map_one,map_one]

noncomputable def toggle (p : Triple i.N) (x : p.M) : Bool := by
  classical
  exact decide (x*p.inc (pen i) ≠ p.inc (pen i)*x)

theorem pen_law (x : p.M) :
    x*p.inc (pen i) = h.tip.add (p.inc (pen i)*x) (toggle p x) := by
  by_cases hx : x*p.inc (pen i) = p.inc (pen i)*x
  · simp [toggle,hx]
  have hh : ⁅x,p.inc (pen i)⁆ ∈ series p.M 5 := by
    rw [← commutatorElement_inv];exact inv_mem (br_mem h.pen_mem x)
  have he := h.tip_unique hh (fun e => hx (commutatorElement_eq_one_iff_commute.mp e).eq)
  rw [toggle,decide_eq_true hx,Tip.yes,← h.tip.central]
  change _ = p.inc i.W * _
  rw [← he,commutatorElement_def]
  group
end Valid
end Gruppen2048.Flat.V
