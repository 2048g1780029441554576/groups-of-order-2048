module
public import Gruppen2048.FlatVDecompose

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index} {s : Site}

theorem Site.Matches.eligible {p : Triple s.i.N} (h : s.Matches p) (hp : Valid p) :
    s.eligible (actual p) := by
  obtain ⟨hx,hy,hz⟩ := h
  rw [Site.eligible_iff,meets_iff,meets_iff,meets_iff,Site.rels,val_Z,val_Z,val_Z,
    ← hx,← hy,← hz]
  exact ⟨p.r.fix,p.s.fix,p.t.fix,⟨p.rs.lower,p.rs.upper⟩,⟨p.rt.lower,p.rt.upper⟩,
    ⟨p.st.lower,p.st.upper⟩,p.diamond,hp.full⟩

theorem extra_central {a : Form} (ha : FreeH i a) (b : Form) (j : ℕ) (u : i.N) :
    extra i (a.val.testBit j) (b.val.testBit j)*u =
      u*extra i (a.val.testBit j) (b.val.testBit j) := by
  have hc : (a.val.testBit j && i.rho) = false := by
    cases he : i.rho
    · simp
    rw [ha he];simp
  obtain ⟨x,e⟩ := u
  let k : K i.old := if b.val.testBit j then v else 1
  have hh : k*x = x*k := by
    unfold k
    split;exact (validCenter _ x).1
    rw [one_mul,mul_one]
  have ht : i.step.turn e k = k := by
    rw [Index.turn_value]
    unfold k
    split;exact (tau_terms _ _).2.1;exact (tau_terms _ _).1
  have hs : i.step.turn (a.val.testBit j) x = x := by rw [Index.turn_value,hc];simp [tau]
  change Step.M.mk (k*i.step.turn _ x*i.step.carry _ e) (_ ^^ e) =
    Step.M.mk (x*i.step.turn e k*i.step.carry e _) (e ^^ _)
  simp only [extra,hs,ht,hh,Step.carry,Bool.and_comm,Bool.xor_comm]
  rfl

theorem varied_cross {x : Addr i} {a : Form} (ha : FreeH i a) (b : Form) (j : ℕ) (k : i.N) :
    act x (act x k) * vary (baseSq i x) a b j = vary (baseSq i x) a b j * k := by
  have hh : act x (act x k)*baseSq i x = baseSq i x*k := (solo x).cross k
  rw [vary,← mul_assoc,hh,mul_assoc,mul_assoc,extra_central ha]

theorem Compatible.varied {x y : Addr i} (h : Compatible x y) (hi : Active i) {a : Form}
    (ha : FreeH i a) (b : Form) (j : ℕ) (k : i.N) :
    act y (act x k) * vary (anchor x y) a b j =
      vary (anchor x y) a b j * act x (act y k) := by
  rw [vary,← mul_assoc,h.cross hi,mul_assoc,mul_assoc,extra_central ha]

theorem extra_phi (i : Index) (a b : Bool) : extra i a b ∈ i.phi := by
  change oddZ (if b then (v : K i.old) else 1) = false
  split;exact ov _;exact o1 _

theorem vary_phi {k : i.N} (hk : k ∈ i.phi) (a b : Form) (j : ℕ) : vary k a b j ∈ i.phi :=
  mul_mem hk (extra_phi _ _ _)

theorem anchor_phi (hi : Active i) (x y : Addr i) : anchor x y ∈ i.phi :=
  mul_mem (inv_mem (comp_phi (products i hi) y x)) (comp_phi (products i hi) x y)

theorem diff_phi (hi : Active i) (x : Addr i) : (actionImg i x).Z*i.Z⁻¹ ∈ i.phi := by
  rw [val_Z]
  change Index.odd _ = false
  rw [Index.odd_mulN,show Index.odd (act x i.Z) = _ from (act_normal hi x).1.odd i.Z,
    ← Index.odd_mulN,mul_inv_cancel]
  exact o1 _
end Gruppen2048.Flat.V
